#!/usr/bin/env python3
# Derived from juniper-here/verified-risch, https://github.com/juniper-here/verified-risch,
# file compare/run_rtb.py at commit 5094a236c4c65b759959521ecb2a87473c540e43.
# Copyright 2026 the verified-risch authors (juniper-here).
# Licensed under the Apache License, Version 2.0 (see LICENSE and NOTICE at the repository root).
# Modified in this repository (RischTragerBronstein): default binary .lake/build/bin/rtb; option
# --mode passes rtb's mode flag (--total, --ref, --nocert); the whole answer block is kept
# (field "text", for the refusal clusters and the antiderivative) and the "no answer"/"outside"
# reason line is recorded (field "reason"); the parent runs at the priority it was started with
# (start it with `nice`); by default one rtb process per formula, the formula as an argument
# (--chunk 1, --timeout 30): in stdin batch mode rtb's abandoned time-limited computations keep
# running in their threads and slow the rest of the chunk down; Python 3.9 compatible.
"""Run the rtb executable on `E | formula` lines and record its answers.

Usage: run_rtb.py INPUT OUTPUT.jsonl [--rtb PATH] [--mode --total|--ref|--nocert]
                  [--chunk N] [--timeout S] [--shard k/n]

verdict: E (elementary), N (not elementary), U (no decision / unsupported / outside),
T (no answer within rtb's own time limit, or the chunk timed out).
cert: the bracketed provenance lines rtb prints (which theorem backs the answer), if any.
The output is appended to and resumed: items already in OUTPUT are skipped.
"""
import json, subprocess, sys, argparse, os

def parse_blocks(text):
    blocks, cur = [], None
    for line in text.splitlines():
        if line.startswith("∫ "):
            if cur:
                blocks.append(cur)
            cur = {"head": line, "lines": []}
        elif cur is not None:
            cur["lines"].append(line.strip())
    if cur:
        blocks.append(cur)
    return blocks

def classify(b):
    body = [l for l in b["lines"] if l]
    cert = [l for l in body if l.startswith("[") and not l.endswith("ms]")]
    ms = [l for l in body if l.startswith("[") and l.endswith("ms]")]
    plain = [l for l in body if not l.startswith("[")]
    v, reason = "U", ""
    for l in plain:
        if l.startswith("not elementary"):
            v = "N"; break
        if l.startswith("elementary"):
            v = "E"; break
        if "no answer within the time limit" in l:
            v = "T"; reason = l; break
    if v == "U":
        reason = " ".join(l for l in plain if not l.startswith("integrand ="))[:400]
    anti = [l for l in body if l.startswith("antiderivative") or l.startswith("level ")
            or l.startswith("base ") or l.startswith("t") and ":=" in l]
    return {"verdict": v, "cert": cert[:3], "reason": reason, "ms": ms[-1] if ms else "",
            "detail": " ".join(anti)[:300], "text": "\n".join(body)[:4000]}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("input"); ap.add_argument("output")
    ap.add_argument("--rtb", default=".lake/build/bin/rtb")
    ap.add_argument("--mode", default="", help="one of --total, --ref, --nocert (default mode if empty)")
    ap.add_argument("--chunk", type=int, default=1, help="1: one process per formula (default); "
                    "N > 1: N formulas per process on stdin")
    ap.add_argument("--timeout", type=float, default=30, help="seconds per process")
    ap.add_argument("--shard", default="0/1", help="k/n: only items with index %% n == k")
    a = ap.parse_args()
    items = []
    for line in open(a.input, encoding="utf-8"):
        line = line.strip()
        if not line or line.startswith("#") or "|" not in line:
            continue
        e, f = [s.strip() for s in line.split("|", 1)]
        items.append((len(items), e, f))
    done = set()
    if os.path.exists(a.output):
        done = {json.loads(l)["i"] for l in open(a.output) if l.strip().endswith("}")}
    k_, n_ = (int(v) for v in a.shard.split("/"))
    items = [it for it in items if it[0] not in done and it[0] % n_ == k_]
    cmd = [a.rtb, "--time"] + ([a.mode] if a.mode else [])
    with open(a.output, "a") as out:
        for k in range(0, len(items), a.chunk):
            chunk = items[k:k + a.chunk]
            inp = "".join(f + "\n" for _, _, f in chunk)
            try:
                if a.chunk == 1:
                    p = subprocess.run(cmd + [chunk[0][2]], capture_output=True, text=True,
                                       timeout=a.timeout)
                else:
                    p = subprocess.run(cmd, input=inp, capture_output=True, text=True,
                                       timeout=a.timeout)
                blocks = parse_blocks(p.stdout)
            except subprocess.TimeoutExpired as ex:
                so = ex.stdout or b""
                blocks = parse_blocks(so.decode() if isinstance(so, bytes) else so)
            for j, (i, e, f) in enumerate(chunk):
                r = classify(blocks[j]) if j < len(blocks) else {"verdict": "T", "detail": "process timeout (%g s) or crash" % a.timeout}
                out.write(json.dumps({"i": i, "expect": e, "formula": f, "rtb": r}) + "\n")
            out.flush()

if __name__ == "__main__":
    main()
