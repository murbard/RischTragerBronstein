#!/usr/bin/env python3
"""Portable version of scripts/bench.sh (no GNU timeout / date needed):
   usage: scripts/bench.py [time limit per formula in seconds, default 20] [test file]
          [--total | --ref | --nocert]
Runs every vector of the test file through the `rtb` executable and reports the answer, whether
it is the expected one, the wall time, and the counts of certified answers. `--total`: the
strict mode; `--ref`: the value of the verified function `Uni.uDecide`, without certificates
(the vectors outside its class are counted apart); `--nocert`: the same without any certificate
search or certificate data, the total deciders alone (`refText s false false`)."""
import subprocess, sys, time, os
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
flags = [a for a in sys.argv[1:] if a.startswith("--")]
args = [a for a in sys.argv[1:] if not a.startswith("--")]
total = bool(flags)
lim = float(args[0]) if args else 20.0
path = args[1] if len(args) > 1 else "tests/integrals.txt"
R = ".lake/build/bin/rtb"
ok = bad = slow = unk = full = eonly = chg = outside = 0
tsum = 0.0
worst = (0.0, "")
for line in open(path, encoding="utf-8"):
    line = line.rstrip("\n")
    if not line or line.startswith("#"):
        continue
    want, f = line.split("|", 1)
    want, f = want.strip(), f.strip()
    t0 = time.time()
    try:
        out = subprocess.run([R] + flags + [f], capture_output=True,
                             text=True, timeout=lim).stdout
        got = None
    except subprocess.TimeoutExpired:
        out, got = "", "TIMEOUT"
    dt = time.time() - t0
    if got is None:
        # the answer lines, without the bracketed certificate tags (whose text may quote either
        # answer, e.g. "non-constant gives N, constant gives E")
        ans = "\n".join(l for l in out.splitlines() if not l.strip().startswith("["))
        if "outside the class" in ans: got = "OUTSIDE"
        elif "not elementary" in ans: got = "N"
        elif "elementary" in ans: got = "E"
        elif "no answer" in ans: got = "NOANS"
        else: got = "REJECT"
    if "[certified" in out:
        if got == "N" or "[certified: decision and antiderivative" in out \
                or "[certified antiderivative:" in out:
            full += 1
        else:
            eonly += 1
    elif "[after the change of variable" in out:
        chg += 1
    if got == want:
        st = "ok"; ok += 1; tsum += dt
        if dt > worst[0]: worst = (dt, f)
    elif got == "TIMEOUT": st = "SLOW"; slow += 1
    elif got == "OUTSIDE": st = "outside"; outside += 1
    elif got in ("NOANS", "REJECT"): st = got; unk += 1
    else: st = "WRONG"; bad += 1
    print(f"{st:8} {want:5} {dt:8.3f}s  {f}")
print(f"ok {ok}, wrong {bad}, timeout({lim:g}s) {slow}, no answer/rejected {unk}"
      + (f", outside the class {outside}" if total else ""))
print(f"complete certified answers: {full}; elementary certified without its antiderivative: "
      f"{eonly}; certified after a change of variable made by the tool: {chg}")
print(f"total time of the correct answers {tsum:.1f}s, slowest {worst[0]:.2f}s ({worst[1]})")
sys.exit(1 if bad else 0)
