"""Integer certificates for consecutive failures in all one-edge closures.
Run python -B certificar_rachas.py. No external dependencies.
"""
from math import factorial, isqrt

def certify(t,lo,hi):
    # This implementation selects t for which m^2=2^(t+1)t exactly.
    m=isqrt(t << (t+1))
    assert m*m==t << (t+1) and t>=128 and t<=lo<=hi<=4*t
    n=m*t
    J=8*t
    x=t*t
    assert 500*t*t<m and 10*t<m
    # Relative error for normalized coefficients (see equation (2) in the Note).
    den=m*factorial(J)**2
    err=500*t*t*factorial(J)**2+4*m*(4*x)**J
    assert err<den
    print('t =',t,'m =',m,'p =',lo,'..',hi,'length =',hi-lo+1)
    for r in (1,2):   # rho = r/2
        # Fixed-point interval for (S_p+rho*n/(2*(p+1))) with J terms plus j=0.
        # Evaluate S_p from the last term inward, rounding out at each step.
        Q=1<<96
        A={}
        for p in range(lo-1,hi+2):
            a=b=Q
            for j in range(J,0,-1):
                d=j*(p+j)
                a,b=Q+x*a//d, Q+(x*b+d-1)//d
            d=4*(p+1)
            A[p]=((a+r*n*Q//d)*(den-err),(b+(r*n*Q+d-1)//d)*(den+err))
        margin=10**30
        for p in range(lo,hi+1):
            left=p*A[p-1][0]*A[p+1][0]
            right=(p+1)*A[p][1]**2
            assert left>right,(t,p,r)
            margin=min(margin,10**9*(left-right)//right)
        print('rho =',r,'/2, D-1 >=',margin,'/ 10^9')
if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    certify(128,334,344)
    certify(512,1356,1399)
