-- Uniform residual model. Finite checks verify the symbolic implementation;
-- the all-dimension statements are proved in the manuscript.
scan(toList(2..6),d -> (
 R := QQ[aa_1..aa_d,bb_1..bb_d,P0,Q0];
 vv := gens R;
 al := take(vv,d); be := take(drop(vv,d),d);
 pp := vv#(2*d); qq := vv#(2*d+1);
 raw := ideal apply(d,j -> pp*al#j-qq*be#j);
 M := matrix(join(apply(d,j -> {al#j,be#j}),{{qq,pp}}));
 J := minors(2,M);
 assert(saturate(raw,ideal(pp*qq))==J);
 assert(dim(R/J)==d+2 and degree(R/J)==d+1);
 C := res coker gens J;
 assert(length C==d);
 scan(toList(1..d),j -> assert(rank C_j==j*binomial(d+1,j+1)));
 print("ambient dimension",d,"cone dimension",d+2,"degree",degree(R/J),
       "resolution ranks",apply(toList(0..d),j -> rank C_j));
 ));

-- A genuinely two-parameter source in dimension three.
S=QQ[u,v,z];
scan({{0,0},{0,1},{1,0},{1,2}},tt -> (
 I := ideal(u^4+v^4,u^2*v^2+tt#0*v^4,z^4+tt#1*v^4);
 assert(dim(S/I)==0 and degree(S/I)==64);
 assert(degree(S/(I+ideal(v,z)))==4);
 assert(degree(S/(I+ideal(u,z)))==4);
 assert(degree(S/(I+ideal(u*v,z)))==(if tt=={0,0} then 8 else 7));
 ));

-- The complete two-parameter fibre algebra and its Schubert block.
R=QQ[t1,t2,e1,e2,f1,f2];
leftH=e1^2-e2; rightH=f1^2-f2;
G=ideal(e1^3-2*e1*e2,e1^4-3*e1^2*e2+e2^2,
        f1^3-2*f1*f2,f1^4-3*f1^2*f2+f2^2);
J=G+ideal(t1*leftH*rightH,t2*leftH*rightH);
special=J+ideal(t1,t2); general=J+ideal(t1-1,t2);
assert(degree(R/special)==36 and degree(R/general)==27);
assert(saturate(J,ideal(t1))==G+ideal(leftH*rightH));
block=flatten apply({leftH,e1*e2,e2^2},a -> apply({rightH,f1*f2,f2^2},b -> a*b));
scan(block,w -> assert((t1*w)%J==0 and (t2*w)%J==0));
assert(rank sub(last coefficients matrix{apply(block,w -> w%special)},QQ)==9);

-- Independently compute the minors of the module presentation over the base.
B=QQ[s1,s2];
pres=matrix{{s1,s2}};
big=pres++pres++pres;
assert(minors(3,big)==(ideal(s1,s2))^3);
assert(minors(2,big)==(ideal(s1,s2))^2);
assert(minors(1,big)==ideal(s1,s2));
assert(degree(B/(ideal(s1,s2))^9)==45);
print "PASS: dimensions 2--6 residual models, all resolution ranks, two-parameter family and determinantal-ideal powers";
