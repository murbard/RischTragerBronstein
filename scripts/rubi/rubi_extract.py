#!/usr/bin/env python3
# Derived from juniper-here/verified-risch, https://github.com/juniper-here/verified-risch,
# file compare/rubi_extract.py at commit 5094a236c4c65b759959521ecb2a87473c540e43.
# Copyright 2026 the verified-risch authors (juniper-here).
# Licensed under the Apache License, Version 2.0 (see LICENSE and NOTICE at the repository root).
# Modified in this repository (RischTragerBronstein): the full Rubi reference result and the
# problem's relative path are kept in the metadata (not cut at 300 characters); options
# --sample N / --seed S draw a reproducible random subset of the kept problems; the dead clause
# of the special-function test was removed; the input filter is unchanged.
"""Turn Rubi's Mathematica-syntax test files into `E | formula` lines for rtb and SymPy.

Usage: rubi_extract.py OUT.txt OUT.meta.jsonl [--sample N] [--seed S] FILE.m [FILE.m ...]

The Rubi test suite (RuleBasedIntegration/MathematicaSyntaxTestSuite, MIT licence) is not part
of this repository: clone it somewhere and pass the .m files.

Each Rubi problem is {integrand, var, steps, optimal antiderivative, ...}.
- The integration variable is renamed to x; every other symbol is replaced by a small
  integer (2, 3, 5, 7, 11, ... by sorted name), so the integrand is a concrete function of x.
- Problems whose integrand uses anything outside x, rationals, + - * /, powers, exp, log,
  sqrt, trig, inverse trig and hyperbolic functions are skipped (pi, E, I, Abs, special
  functions, ...), since rtb's input language is limited to these.
- Label: E if Rubi's optimal antiderivative (after the same substitution) is elementary,
  N if it uses special functions or is left unintegrated. N is only Rubi's form of the answer,
  not a proof of non-elementarity (with the parameters replaced by numbers, a hypergeometric
  answer is often elementary).
"""
import json, sys, signal, random, os
from sympy import Symbol, Integer, Function, Integral
from sympy.parsing.mathematica import parse_mathematica
import sympy

ELEM = {sympy.exp, sympy.log, sympy.sin, sympy.cos, sympy.tan, sympy.cot, sympy.sec, sympy.csc,
        sympy.asin, sympy.acos, sympy.atan, sympy.acot, sympy.sinh, sympy.cosh, sympy.tanh,
        sympy.coth, sympy.asinh, sympy.acosh, sympy.atanh, sympy.acot, sympy.asec, sympy.acsc}
INPUT_OK = {sympy.exp, sympy.log, sympy.sin, sympy.cos, sympy.tan, sympy.asin, sympy.acos,
            sympy.atan, sympy.sinh, sympy.cosh, sympy.tanh, sympy.asinh, sympy.acosh, sympy.atanh}
PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]

def split_top(s):
    out, depth, cur = [], 0, []
    for ch in s:
        if ch in "[({":
            depth += 1
        elif ch in "])}":
            depth -= 1
        if ch == "," and depth == 0:
            out.append("".join(cur)); cur = []
        else:
            cur.append(ch)
    out.append("".join(cur))
    return [p.strip() for p in out]

def funcs(e):
    return {a.func for a in e.atoms(Function)} | ({Integral} if e.has(Integral) else set())

def ok_input(e):
    if e.has(sympy.pi, sympy.E, sympy.I, sympy.zoo, sympy.nan, sympy.oo):
        return False
    return all(f in INPUT_OK for f in funcs(e))

def to_rtb(e):
    return str(e).replace("**", "^")

class TO(Exception):
    pass

def handler(*_):
    raise TO()

def main():
    args = sys.argv[1:]
    sample, seed = None, 0
    if "--sample" in args:
        k = args.index("--sample"); sample = int(args[k + 1]); del args[k:k + 2]
    if "--seed" in args:
        k = args.index("--seed"); seed = int(args[k + 1]); del args[k:k + 2]
    out_txt, out_meta, files = args[0], args[1], args[2:]
    x = Symbol("x")
    n_all = 0
    kept = []
    signal.signal(signal.SIGALRM, handler)
    for path in files:
        for ln, line in enumerate(open(path, encoding="utf-8"), 1):
            line = line.strip()
            if not (line.startswith("{") and line.endswith("}")):
                continue
            n_all += 1
            parts = split_top(line[1:-1])
            if len(parts) < 4:
                continue
            signal.alarm(5)
            try:
                f = parse_mathematica(parts[0])
                v = parse_mathematica(parts[1])
                res = parse_mathematica(parts[3])
                if not isinstance(v, Symbol):
                    continue
                syms = sorted((f.free_symbols | res.free_symbols) - {v}, key=str)
                sub = {v: x}
                sub.update({s: Integer(PRIMES[k % len(PRIMES)]) for k, s in enumerate(syms)})
                f2 = f.subs(sub)
                res2 = res.subs(sub)
                if not f2.has(x) or not ok_input(f2):
                    continue
                special = not all(g in ELEM for g in funcs(res2))
                label = "N" if special else "E"
                s = to_rtb(f2)
            except (TO, Exception):
                continue
            finally:
                signal.alarm(0)
            kept.append(("%s | %s\n" % (label, s),
                         {"file": os.path.basename(os.path.dirname(path)) + "/" + os.path.basename(path),
                          "line": ln, "label": label,
                          "params": {str(k): int(val) for k, val in sub.items() if k != v},
                          "var": str(v), "rubi_integrand": parts[0], "rubi_result": parts[3]}))
    if sample is not None and sample < len(kept):
        random.Random(seed).shuffle(kept)
        kept = sorted(kept[:sample], key=lambda r: (r[1]["file"], r[1]["line"]))
    with open(out_txt, "w") as ft, open(out_meta, "w") as fm:
        for t, m in kept:
            ft.write(t)
            fm.write(json.dumps(m) + "\n")
    print("problems %d, kept %d" % (n_all, len(kept)), file=sys.stderr)

if __name__ == "__main__":
    main()
