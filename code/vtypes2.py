"""vtypes2.py -- independent row-type enumeration (does not use typelib.py).
Row of orbit matrix: nonneg ints, sum S=K=lam+m+1, sum a(a-2)=m^2-1, length<=v=n-m^2, any two entries product<=lam.
Equivalently entries>=2 satisfy sum a(a-1) = (m^2-1)+S, sum a <= S, ones = S - sum a.
Usage: python vtypes2.py line m1 m2 ...   (types on lam = 2m+4, Theorem 1.1)
       python vtypes2.py band M          (Theorem 1.4: no type for 0 < lam <= 2m; types at lam = 0 and 2m+2)
"""
import sys, ctypes, math
try: ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x40)
except Exception: pass
def types(m, lam):
    n = (m+1)**2 + lam; v = n - m*m; S = lam + m + 1; T = m*m - 1 + S
    out = []
    def rec(parts, maxa, rem_f, rem_s):
        if rem_f == 0:
            ones = rem_s
            if ones > 0 and parts and parts[0]*1 > lam: return
            if len(parts) + ones <= v: out.append((tuple(parts), ones))
            return
        for a in range(min(maxa, rem_s), 1, -1):
            f = a*(a-1)
            if f > rem_f: continue
            if parts and parts[0]*a > lam: continue
            # bound: remaining f achievable with parts <= a using sum <= rem_s-a: max f per unit sum = (a-1)
            if rem_f - f > (a-1)*(rem_s - a): continue
            rec(parts+[a], a, rem_f - f, rem_s - a)
    rec([], S, T, S)
    return out
def fmt(t):
    parts, ones = t
    from collections import Counter
    c = Counter(parts); s = ["%d^%d"%(a,k) if k>1 else str(a) for a,k in sorted(c.items(), reverse=True)]
    if ones: s.append("1^%d"%ones)
    return "{"+",".join(s)+"}"
if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "line":   # lam = 2m+4
        for m in map(int, sys.argv[2:]):
            ts = types(m, 2*m+4)
            print("m=%d lam=%d n=%d p=%d:"%(m, 2*m+4, (m+2)**2+1, (m+2)**2+1-m), [fmt(t) for t in ts], flush=True)
    elif mode == "band":
        M = int(sys.argv[2]); bad = []
        for m in range(1, M+1):
            for lam in range(2, 2*m+1, 2):
                if types(m, lam): bad.append((m, lam))
        print("band m<=%d: cases with a type:"%M, bad)
        # just outside: lam=0 and lam=2m+2 must have types
        print("lam=0 / lam=2m+2 without type:", [m for m in range(1, M+1) if not types(m,0) or not types(m,2*m+2)])
        for m in (1,2,3,4,5):
            print(" m=%d lam=0:"%m, [fmt(t) for t in types(m,0)], " lam=2m+2:", [fmt(t) for t in types(m,2*m+2)])
