-- Family I_t=(u^4+v^4,u^2*v^2+t*v^4), away from t^2+1=0.
S=QQ[u,v];
scan({0,1,2},t0 -> (
 I := ideal(u^4+v^4,u^2*v^2+t0*v^4);
 assert(dim(S/I)==0 and degree(S/I)==16);
 g := degree(S/(I+ideal(u*v)));
 assert(g==(if t0==0 then 8 else 7));
 assert(degree(S/(I+ideal(u)))==4);
 assert(degree(S/(I+ideal(v)))==4);
 print(t0,"source length",16,"McKay ranks",{g,g+8,8});
 ));
R=QQ[t,e1,e2,f1,f2];
h2=e1^2-e2; h3=e1^3-2*e1*e2; h4=e1^4-3*e1^2*e2+e2^2;
k2=f1^2-f2; k3=f1^3-2*f1*f2; k4=f1^4-3*f1^2*f2+f2^2;
G=ideal(h3,h4,k3,k4);
J=G+ideal(t*h2*k2);
F0=J+ideal(t); F1=J+ideal(t-1);
assert(degree(R/F0)==36);
assert(degree(R/F1)==27);
assert(saturate(J,ideal t)==G+ideal(h2*k2));
-- Schubert basis on Gr(2,4): empty, (1), (1,1), (2), (2,1), (2,2).
ls={1_R,e1,e2,h2,e1*e2,e2^2};
rs={1_R,f1,f2,k2,f1*f2,f2^2};
torsion=flatten apply(drop(ls,3),l -> apply(drop(rs,3),r -> l*r));
assert(#torsion==9);
scan(torsion,z -> assert((t*z)%J==0));
assert(rank sub(last coefficients matrix{apply(torsion,z -> z%F0)},QQ)==9);
assert((e1^2*f1^2)%F1 == (e1^2*f1^2-h2*k2)%F1);
assert((h2*k2)%F0 != 0 and (h2*k2)%F1 == 0);
print "PASS: Cartier wall, 36-to-27 fibre jump, nine independent t-torsion Schubert classes";
