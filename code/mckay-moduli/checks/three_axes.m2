-- the family x^2+y^2+z^2, t*y^2+x*z+y*z, s*z^2+x*y and its predicted fibre
R=QQ[x,y,z]; src=(s,t)->ideal(x^2+y^2+z^2,t*y^2+x*z+y*z,s*z^2+x*y);
scan({(0,0),(0,1/5),(1/7,0),(1/7,1/5)},p->(I:=src p; assert(dim I==0 and degree I==8 and I==ideal apply(flatten entries gens I,f->f));
 assert(radical I==ideal vars R);
 colen:=degree(I+ideal(x*y,x*z,y*z)); a:=matrix{{1,1,1},{0,p#1,0},{0,0,p#0}}; assert(colen==1+6-rank a)));
B=QQ[s,t]; T=B[x1,x2,x3];
a=matrix{{1_B,1,1},{0,t,0},{0,0,s}}; th={x1,x2,x3};
I=ideal(x1^2,x2^2,x3^2); scan({(0,1),(0,2),(1,2)},q->I=I+promote(minors(2,a_{q#0,q#1}),T)*ideal(th#(q#0)*th#(q#1)));
assert(I==ideal(x1^2,x2^2,x3^2,t*x1*x2,s*x1*x3,s*x2*x3,t*x2*x3));
M=coker diagonalMatrix{t,s}++coker matrix{{s,t}}++coker matrix{{s,t}}++B^4;
assert(fittingIdeal(7,M)==ideal(s,t) and fittingIdeal(6,M)==(ideal(s,t))^2);
len=(s0,t0)->(U:=QQ[w_1..w_3]; degree((map(U,T,{w_1,w_2,w_3,s0,t0})) I));
assert((len(1,1),len(1,0),len(0,1),len(0,0))==(4,5,5,8));
<<"three axes: source length 8, intersection lengths, relative algebra, Fitting ideals, lengths 4,5,5,8 OK"<<endl;
exit 0
