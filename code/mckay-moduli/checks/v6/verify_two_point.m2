needsPackage "InverseSystems";
S=QQ[u1,v1,u2,v2,Degrees=>{{1,0},{0,1},{1,0},{0,1}}];
checkTwoPoint = lam -> (
    use S;
    pts := flatten apply(#lam,b -> apply(lam#b,a -> {a,b}));
    pairs := subsets(pts,2);
    duals := apply(pairs,p -> u1^(p#0#0)*v1^(p#0#1)*u2^(p#1#0)*v2^(p#1#1)
                            -u1^(p#1#0)*v1^(p#1#1)*u2^(p#0#0)*v2^(p#0#1));
    J := ideal fromDual(matrix{duals},DividedPowers=>false);
    m := sum lam; c := first lam; r := #lam;
    assert(dim(S/J)==0);
    assert(degree(S/J)==m*(m-1));
    expected := ideal(v1,u2,u1^c,v2^r,u1^(c-1)*v2^(r-1));
    assert(trim(J+ideal(v1,u2))==trim expected);
    assert(degree(S/expected)==c*r-1);
    if lam=={4,3,1} then assert(apply(6,d -> numColumns basis({d,1},S/J))=={2,4,6,6,3,1});
    if lam=={4,2,2} then assert(apply(6,d -> numColumns basis({d,1},S/J))=={2,4,4,4,2,0});
    print(lam,degree(S/J),degree(S/expected));
    );
scan({{2},{1,1},{2,1},{2,2},{3,1},{3,2},{3,2,1},{4,2},{4,1,1},
      {4,3,1},{4,2,2},{3,3,3},{5,3,1},{4,4,2,1}},checkTwoPoint);
print "PASS: 14 independent apolar-ideal and mixed-fibre checks, plus both displayed character rows";
