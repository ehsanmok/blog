-- Full Hilbert chart, saturated before the source is specialized.
-- Normality is NOT asserted by this verifier.
R=QQ[a0,a1,a2,a3,b0,b1,b2,b3,c0,c1,c2,c3,s,p,y];
aa=matrix{{a0},{a1},{a2},{a3}};
bb=matrix{{b0},{b1},{b2},{b3}};
cc=matrix{{c0},{c1},{c2},{c3}};
U=matrix{{0,0,a0,b0},{1,0,a1,b1},{0,1,a2,b2},{0,0,a3,b3}};
V=matrix{{0},{0},{0},{1}} | bb | U*bb | cc;
chart=trim ideal(U*V-V*U);
print("chart",numgens chart,dim(R/chart));
-- P(u)=u^2-s*u+p. u^2=s*u-p, u^3=(s^2-p)*u-s*p.
inc=chart+ideal(-s*p-a0+a2*p,s^2-p-a1-a2*s,
 b0-b2*p,b1+b2*s,c0-c2*p,c1+c2*s,
 a0+a3*y,b0+b3*y,y^2-c0-c3*y);
marked=trim saturate(inc,ideal(p*y*(s^2-4*p)));
print("marked",numgens marked,dim(R/marked));
assert(isPrime marked);
assert(dim(R/marked)==5);
fiber=trim(marked+ideal(a0,a1,a2,a3,b0,b1,b2,b3,c0,c1,c2,c3));
print("fiber",degree(R/fiber));print fiber;
expected=ideal(a0,a1,a2,a3,b0,b1,b2,b3,c0,c1,c2,c3,y^2,p*y,s*y,p^2,s*p,s^2-p);
assert(fiber==trim expected);
print "PASS: direct non-complete-intersection (3,1) marked fibre equals predicted length four algebra";
