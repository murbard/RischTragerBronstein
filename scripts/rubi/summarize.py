#!/usr/bin/env python3
# Derived from juniper-here/verified-risch, https://github.com/juniper-here/verified-risch,
# file compare/summarize.py at commit 5094a236c4c65b759959521ecb2a87473c540e43.
# Copyright 2026 the verified-risch authors (juniper-here).
# Licensed under the Apache License, Version 2.0 (see LICENSE and NOTICE at the repository root).
# Modified in this repository (RischTragerBronstein): only the tools present in the CAS file are
# tabulated (FriCAS is optional); joins on the formula as well as the index, so that rtb and CAS
# files of different extractions are not mixed up.
"""Join rtb and CAS result files and list where the tools disagree.

Usage: summarize.py RTB.jsonl CAS.jsonl [--md OUT.md] [--conflicts OUT.jsonl]

A conflict is a pair of definite answers (E vs N) on the same integrand. rtb answers backed by a
"[certified" line are marked; FriCAS "N" answers that only mean "used a special function" are
marked special. Every conflict is a bug in somebody, or a difference in reading the input
(branches of roots, dependent exponentials), and needs a look.
"""
import json, sys, argparse
from collections import Counter

SPECIAL = ("erf", "Ei(", "Si(", "Ci(", "Shi(", "Chi(", "li(", "fresnel", "dilog", "polylog",
           "Gamma", "elliptic", "lambertW", "bessel", "airy", "weierstrass", "meijerG", "hypergeometric")

def load(paths, key):
    d = {}
    lines = [l for p in paths.split(",") for l in open(p)]
    for line in lines:
        line = line.strip()
        try:
            r = json.loads(line)
        except ValueError:
            continue
        d[r["i"]] = r
    return d

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("rtb"); ap.add_argument("cas")
    ap.add_argument("--md"); ap.add_argument("--conflicts")
    a = ap.parse_args()
    R, C = load(a.rtb, "rtb"), load(a.cas, "cas")
    ids = sorted(i for i in set(R) & set(C) if R[i]["formula"] == C[i]["formula"])
    tools = ["rtb"] + [t for t in ("fricas", "sympy") if any(t in C[i] for i in ids)]
    counts = {t: Counter() for t in tools}
    vs_expect = {t: Counter() for t in tools}
    conflicts = []
    for i in ids:
        r, c = R[i], C[i]
        v = {"rtb": r["rtb"], "fricas": dict(c.get("fricas", {})), "sympy": c.get("sympy", {})}
        fd = v["fricas"].get("detail", "")
        if v["fricas"].get("verdict") == "E" and any(k in fd for k in SPECIAL):
            v["fricas"].update(verdict="N", special=True)
        exp = r["expect"]
        for t in tools:
            x = v[t].get("verdict", "?")
            counts[t][x] += 1
            if x in "EN":
                vs_expect[t]["agree" if x == exp else "disagree"] += 1
        definite = {t: v[t]["verdict"] for t in tools if v[t].get("verdict") in ("E", "N")}
        if len(set(definite.values())) > 1:
            conflicts.append({"i": i, "expect": exp, "formula": r["formula"],
                              "answers": {t: v[t].get("verdict") for t in tools},
                              "rtb_cert": bool(v["rtb"].get("cert")),
                              "fricas_special": bool(v["fricas"].get("special")),
                              "details": {t: v[t].get("detail", "")[:200] for t in tools}})
    lines = ["| tool | E | N | no decision | timeout | parse | agrees with label | disagrees |",
             "|---|---|---|---|---|---|---|---|"]
    for t in tools:
        k = counts[t]
        lines.append("| %s | %d | %d | %d | %d | %d | %d | %d |" % (
            t, k["E"], k["N"], k["U"], k["T"], k["P"], vs_expect[t]["agree"], vs_expect[t]["disagree"]))
    kinds = Counter()
    for cf in conflicts:
        an = cf["answers"]
        key = "rtb %s%s" % (an["rtb"], "*" if cf["rtb_cert"] else "")
        if "fricas" in tools:
            key += " / fricas %s%s" % (an["fricas"], "(sf)" if cf["fricas_special"] else "")
        if "sympy" in tools:
            key += " / sympy %s" % an["sympy"]
        kinds[key] += 1
    report = "\n".join(["%d integrands compared." % len(ids), ""] + lines +
                       ["", "Conflicting definite answers: %d" % len(conflicts), ""] +
                       ["- %s: %d" % kv for kv in kinds.most_common()])
    print(report)
    if a.md:
        open(a.md, "w").write(report + "\n")
    if a.conflicts:
        with open(a.conflicts, "w") as f:
            for cf in conflicts:
                f.write(json.dumps(cf) + "\n")

if __name__ == "__main__":
    main()
