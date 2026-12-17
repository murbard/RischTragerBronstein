#!/usr/bin/env python3
"""Check rtb's answers on Rubi problems against Rubi's own reference antiderivatives.

Usage: check_rubi.py META.jsonl RTB.jsonl [--cas CAS.jsonl] [--tests tests/integrals.txt]
                     [--out PREFIX] [--maxms 5000]

Inputs: META.jsonl and the `E | formula` file from rubi_extract.py (the i-th line of META is
item i of run_rtb.py's RTB.jsonl); optionally the SymPy results of run_cas.py.
Needs SymPy (run it where SymPy is installed; rtb itself is not run here).

1. Rubi's reference (its optimal antiderivative, the parameters replaced as in rubi_extract.py)
   is differentiated by SymPy and compared with the integrand at 6 points (complex values
   allowed, 30 digits): "verified" if at least 3 points are finite and all finite points agree to
   1e-8 relative; "branch" if some agree and some do not (a branch cut of the reference);
   "failed"/"unparsed" otherwise.
2. Every rtb answer is compared with the label and the verified reference:
   - rtb N where the reference is verified and elementary: a WRONG answer of rtb unless the
     integrand is read differently (listed in PREFIX-wrong.txt; expected empty);
   - rtb E where Rubi's answer uses special functions: Rubi's form, not a conflict (listed);
   - rtb U/T: refusals, clustered by rtb's reason and by the shape of the integrand.
3. PREFIX-newvectors.txt: problems rtb answers E with a certificate tag, under MAXMS ms, whose
   reference is verified and whose integrand (as a SymPy expression) is not already in
   TESTS: proposed new `E | formula` vectors, each preceded by a comment with the Rubi source
   and reference.
"""
import json, re, sys, argparse, signal
from collections import Counter, defaultdict
import sympy
from sympy import Symbol, Integer
from sympy.parsing.mathematica import parse_mathematica
from sympy.parsing.sympy_parser import (parse_expr, standard_transformations,
                                        implicit_multiplication_application, convert_xor)

x = Symbol("x")
TR = standard_transformations + (implicit_multiplication_application, convert_xor)
NS = {n: getattr(sympy, n) for n in ("sqrt", "exp", "log", "sin", "cos", "tan", "asin", "acos",
                                     "atan", "sinh", "cosh", "tanh", "asinh", "acosh", "atanh")}
NS.update(x=x, E=sympy.E, e=sympy.E, pi=sympy.pi)
PTS = [sympy.Rational(31, 100), sympy.Rational(77, 100), sympy.Rational(143, 100),
       sympy.Rational(221, 100), sympy.Rational(-53, 100), sympy.Rational(347, 100)]


class TO(Exception):
    pass


def _alarm(*_):
    raise TO()


def parse_rtb(s):
    return parse_expr(s.replace("^", "**"), local_dict=dict(NS), transformations=TR)


def verify(meta, formula, limit=20):
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(limit)
    try:
        res = parse_mathematica(meta["rubi_result"])
        sub = {Symbol(k): Integer(v) for k, v in meta["params"].items()}
        sub[Symbol(meta.get("var", "x"))] = x
        res = res.subs(sub)
        f = parse_rtb(formula)
        d = sympy.diff(res, x)
        good = bad = 0
        for p in PTS:
            try:
                a = complex(d.evalf(30, subs={x: p}))
                b = complex(f.evalf(30, subs={x: p}))
            except (TypeError, ValueError, ZeroDivisionError):
                continue
            if any(v != v or abs(v) == float("inf") for v in (a.real, a.imag, b.real, b.imag)):
                continue
            if abs(a - b) <= 1e-8 * (1 + abs(b)):
                good += 1
            else:
                bad += 1
        if good >= 3 and bad == 0:
            return "verified"
        if good and bad:
            return "branch"
        return "failed"
    except TO:
        return "timeout"
    except Exception:
        return "unparsed"
    finally:
        signal.alarm(0)


def shape(formula):
    f = formula
    tags = []
    if re.search(r"\b(sin|cos|tan)\(", f): tags.append("trig")
    if re.search(r"\b(asin|acos|atan)\(", f): tags.append("inverse trig")
    if re.search(r"\b(sinh|cosh|tanh|asinh|acosh|atanh)\(", f): tags.append("hyperbolic")
    if "exp(" in f: tags.append("exp")
    if "log(" in f: tags.append("log")
    nr = len(re.findall(r"sqrt\(|\^\(\d+/\d+\)|\^\(-\d+/\d+\)", f))
    if nr: tags.append("radicals:%s" % ("1" if nr == 1 else "2+"))
    return ", ".join(tags) or "rational"


def reason_key(r):
    if r["verdict"] == "T":
        return "time limit: " + ("rtb's own (16 s)" if "16 s" in r.get("reason", "") else "process timeout")
    s = r.get("reason", "") or r.get("detail", "")
    m = re.search(r"unsupported: ([^:(]*)", s)
    if m:
        s = "unsupported: " + m.group(1)
    elif "no answer" in s:
        s = s[s.index("no answer"):]
    elif "outside the class" in s:
        s = s[s.index("outside the class"):]
    s = re.sub(r"y\^\d+ = [^,;)]*", "y^n = …", s)
    s = re.sub(r"-?\d+(/\d+)?", "#", s)
    return s.strip()[:110]


def canon(s):
    try:
        return sympy.srepr(parse_rtb(s))
    except Exception:
        return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("meta"); ap.add_argument("rtb")
    ap.add_argument("--cas"); ap.add_argument("--tests", default="tests/integrals.txt")
    ap.add_argument("--out", default="rubi"); ap.add_argument("--maxms", type=int, default=5000)
    a = ap.parse_args()
    meta = [json.loads(l) for l in open(a.meta)]
    R = {}
    for l in open(a.rtb):
        try:
            r = json.loads(l)
        except ValueError:
            continue
        R[r["i"]] = r
    C = {}
    if a.cas:
        for l in open(a.cas):
            r = json.loads(l); C[r["i"]] = r
    covered = set()
    for line in open(a.tests, encoding="utf-8"):
        if "|" in line and not line.startswith("#"):
            c = canon(line.split("|", 1)[1].strip())
            if c: covered.add(c)
    counts, vstat = Counter(), Counter()
    wrong, branchy, lab, newv = [], [], [], []
    refusal_reason, refusal_shape = Counter(), Counter()
    examples = defaultdict(list)
    seen = set()
    for i in sorted(R):
        r = R[i]; m = meta[i]; v = r["rtb"]["verdict"]
        counts[v] += 1
        if v in "UT":
            k = reason_key(r["rtb"]); refusal_reason[k] += 1
            sh = shape(r["formula"]); refusal_shape[sh] += 1
            if len(examples[k]) < 3: examples[k].append(r["formula"])
            continue
        if m["label"] == "N":
            if v == "E":
                lab.append(r)
            vstat["label N, rtb " + v] += 1
            continue
        st = verify(m, r["formula"])
        vstat["reference " + st + ", rtb " + v] += 1
        if v == "N":
            (wrong if st == "verified" else branchy).append((r, m, st))
        elif v == "E" and st == "verified" and r["rtb"].get("cert"):
            ms = re.search(r"\[(\d+) ms\]", r["rtb"].get("ms", ""))
            if ms and int(ms.group(1)) > a.maxms:
                continue
            c = canon(r["formula"])
            if c is None or c in covered or c in seen:
                continue
            seen.add(c)
            newv.append((r, m))
    out = []
    out.append("# rtb on %d Rubi problems (%s)" % (len(R), a.meta))
    out.append("")
    out.append("rtb verdicts: " + ", ".join("%s %d" % kv for kv in sorted(counts.items())))
    out.append("")
    out.append("Checks against Rubi's reference:")
    for k, n in sorted(vstat.items()):
        out.append("- %s: %d" % (k, n))
    out.append("")
    out.append("WRONG (rtb N, Rubi's elementary reference verified at 6 points): %d" % len(wrong))
    for r, m, st in wrong:
        out.append("- `%s` (%s:%d) reference %s" % (r["formula"], m["file"], m["line"], m["rubi_result"][:200]))
    out.append("")
    out.append("rtb N, Rubi label E, reference not verified (branch cuts, parse failures): %d" % len(branchy))
    for r, m, st in branchy:
        out.append("- `%s` (%s) reference %s: %s" % (r["formula"], st, m["rubi_result"][:160],
                                                   " | ".join(r["rtb"].get("cert", []))[:160]))
    out.append("")
    out.append("rtb E where Rubi's answer uses special functions (Rubi's form; elementary after the substitution): %d" % len(lab))
    for r in lab:
        out.append("- `%s`" % r["formula"])
    out.append("")
    out.append("Refusals (U: no decision, T: time) by reason: %d" % sum(refusal_reason.values()))
    for k, n in refusal_reason.most_common():
        out.append("- %d × %s — e.g. %s" % (n, k, "; ".join("`%s`" % e for e in examples[k])))
    out.append("")
    out.append("Refusals by shape of the integrand:")
    for k, n in refusal_shape.most_common():
        out.append("- %d × %s" % (n, k))
    if C:
        out.append("")
        sc = Counter()
        for i in R:
            if i in C and C[i]["formula"] == R[i]["formula"]:
                sc[(R[i]["rtb"]["verdict"], C[i].get("sympy", {}).get("verdict", "?"))] += 1
        out.append("rtb verdict × SymPy risch_integrate verdict:")
        for (p, q), n in sorted(sc.items()):
            out.append("- rtb %s, SymPy %s: %d" % (p, q, n))
    out.append("")
    out.append("Proposed new vectors (rtb E certified, under %d ms, reference verified, not in %s): %d"
               % (a.maxms, a.tests, len(newv)))
    txt = "\n".join(out) + "\n"
    open(a.out + "-summary.md", "w").write(txt)
    with open(a.out + "-wrong.txt", "w") as f:
        for r, m, st in wrong:
            f.write("%s | %s\n" % ("E", r["formula"]))
    with open(a.out + "-newvectors.txt", "w") as f:
        f.write("# Rubi test-suite integrals (RuleBasedIntegration/MathematicaSyntaxTestSuite, MIT licence)\n"
                "# that rtb answers E with a certificate; check: the derivative of Rubi's reference\n"
                "# antiderivative (parameters replaced by numbers) equals the integrand at 6 points.\n")
        for r, m in newv:
            f.write("# Rubi %s:%d, reference: %s\nE | %s\n" % (m["file"], m["line"],
                    re.sub(r"\s+", " ", m["rubi_result"])[:300], r["formula"]))
    print(txt)


if __name__ == "__main__":
    main()
