# Item 16 instance (numeric, untrusted): ∫ dx/(5+3cos x). Over E = e^{ix}: log part −(i/4)[log(E+1/3) − log(E+3)].
# Real reading Re(c·log p) = Re c·log|p| − Im c·θ, c = −i/4 for p = E+1/3, c = i/4 for p = E+3.
import mpmath as mp
mp.mp.dps = 40
f = lambda x: 1/(5+3*mp.cos(x))
def F_prin(x):
    E = mp.expj(x)
    return mp.re(-(1j/4)*(mp.log(E+mp.mpf(1)/3) - mp.log(E+3)))
def F_cont(x):  # continuous argument of E+1/3: unwrap from x=0 along the path
    E = mp.expj(x); th = mp.atan2(mp.sin(x), mp.cos(x)+mp.mpf(1)/3)
    k = mp.floor((x+mp.pi)/(2*mp.pi)); th = th + 2*mp.pi*k   # one winding per period
    return (th - mp.arg(E+3))/4
for x in [0.3, 2.0, 3.0, 3.3, 5.0]:
    print('x=%.1f  dF_cont=%s  f=%s  dF_prin=%s' % (x, mp.nstr(mp.diff(F_cont, x), 12), mp.nstr(f(x), 12), mp.nstr(mp.diff(F_prin, x), 12)))
eps = mp.mpf('1e-20')
print('jump of principal reading at pi:', mp.nstr(F_prin(mp.pi+eps) - F_prin(mp.pi-eps), 15), ' pi/2 =', mp.nstr(mp.pi/2, 15))
print('jump of continuous reading at pi:', mp.nstr(F_cont(mp.pi+eps) - F_cont(mp.pi-eps), 15))
