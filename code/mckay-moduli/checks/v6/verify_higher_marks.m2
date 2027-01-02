-- Exact fibre rings for arbitrary numbers of branch marks at rectangles.
rectPartitions=(k,w) -> if k==0 then {{}} else flatten apply(toList(0..w),j -> apply(rectPartitions(k-1,j),t -> prepend(j,t)));
completeFunctions=(es,N) -> (
 hh := {1_(ring first es)};
 scan(toList(1..N),d -> hh=append(hh,sum apply(toList(1..min(d,#es)),i -> (-1)^(i-1)*es#(i-1)*hh#(d-i))));
 hh);
schur=(lam,hh) -> det matrix apply(#lam,i -> apply(#lam,j -> (
 d := lam#i-i+j; if d<0 then 0_(ring hh#0) else hh#d)));
runHigher=(c,r,a,b) -> (
 R := QQ[ee_1..ee_a,ff_1..ff_b];
 es := take(gens R,a); fs := drop(gens R,a);
 h := completeFunctions(es,c); k := completeFunctions(fs,r);
 G := ideal(join(drop(h,c-a+1),drop(k,r-b+1)));
 fibreIdeal := trim(G+ideal(h#(c-a)*k#(r-b)));
 predicted := binomial(c,a)*binomial(r,b)-binomial(c-1,a-1)*binomial(r-1,b-1);
 assert(dim(R/fibreIdeal)==0);
 assert(degree(R/fibreIdeal)==predicted);
 lp := rectPartitions(a,c-a); mp := rectPartitions(b,r-b);
 allowed := select(flatten apply(lp,l -> apply(mp,m -> {l,m})),t -> not(t#0#0==c-a and t#1#0==r-b));
 forbidden := select(flatten apply(lp,l -> apply(mp,m -> {l,m})),t -> t#0#0==c-a and t#1#0==r-b);
 assert(#allowed==predicted);
 scan(forbidden,t -> assert((schur(t#0,h)*schur(t#1,k))%fibreIdeal==0));
 polys := apply(allowed,t -> (schur(t#0,h)*schur(t#1,k))%fibreIdeal);
 coeffs := last coefficients matrix{polys};
    assert(rank sub(coeffs,QQ)==predicted);
    topLeft := schur(apply(a,i -> c-a-1),h)*schur(apply(b,i -> r-b),k);
    topRight := schur(apply(a,i -> c-a),h)*schur(apply(b,i -> r-b-1),k);
    assert(trim(fibreIdeal:ideal gens R)==trim(fibreIdeal+ideal(topLeft,topRight)));
 print({c,r,a,b},predicted,"Schubert basis verified");
 );
scan({{3,2,2,1},{4,3,2,1},{4,4,2,2},{5,4,2,2},{5,5,3,2},{6,5,3,2},
      {3,3,1,1},{4,3,3,2},{5,3,2,1},{6,4,2,2}},z -> runHigher(z#0,z#1,z#2,z#3));
-- Universal residual rank-one cone; this is an incidence computation.
T=QQ[P0,Q0,F0,G0,H0,K0];
raw=ideal(P0*F0-Q0*G0,P0*H0-Q0*K0);
normal=trim(raw+ideal(F0*K0-G0*H0));
assert(saturate(raw,ideal(P0*Q0))==normal);
assert(normal==minors(2,matrix{{F0,G0},{H0,K0},{Q0,P0}}));
assert(dim(T/normal)==4);
print "PASS: 10 higher-mark fibre rings, complete Schubert bases, two socle classes, and the universal residual cone";
