-- (1) socle dimension of the n-branch fibre = number of blocks of proportional leading columns
-- (2) facet count d+2^n-1 of the exponent cone of the closure ring
-- (3) hook-module Betti numbers for a nonmonomial source
hfun=(es,N)->(L:={1_(ring first es)};for n from 1 to N do L=append(L,sum for i from 1 to min(n,#es) list (-1)^(i-1)*es#(i-1)*L#(n-i));L);
soc=(a,cs,ps)->(
 n:=#cs; B:=QQ[ff_0..ff_(sum ps-1)];
 Eb:=i->for k from 0 to ps#i-1 list B_((if i==0 then 0 else sum take(ps,i))+k);
 H:=for i to n-1 list hfun(Eb i,cs#i); m:=matrix a;
 I:=ideal flatten for i to n-1 list for k from cs#i-ps#i+1 to cs#i list (H#i)#k;
 for i to n-1 do for l from i+1 to n-1 do if rank submatrix(m,{i,l})==2 then I=I+ideal((H#i)#(cs#i-ps#i)*(H#l)#(cs#l-ps#l));
 s:=degree I-degree(I:ideal vars B);
 blocks:=#unique apply(n,i->select(toList(0..n-1),l->rank submatrix(m,unique{i,l})==1));
 assert(s==blocks); <<toString(a,cs,ps)<<" socle "<<s<<" = blocks OK"<<endl;);
scan({({{1,1}},{4,4},{2,2}),({{1,0},{0,1}},{4,4},{2,2}),({{1,0},{0,1}},{5,3},{3,1}),
 ({{1,1,1},{0,0,0}},{3,3,2},{2,1,1}),({{1,1,1},{0,0,1}},{3,3,2},{2,1,1}),({{1,1,0},{0,1,1}},{3,3,3},{2,1,2}),
 ({{1,1,0,0},{0,0,1,1}},{2,3,2,2},{1,2,1,1}),({{1,1,1,1},{0,0,1,2}},{2,2,2,2},{1,1,1,1})},x->soc x);
needsPackage "FourierMotzkin";
facetTest=(d,n)->(
 e:=i->apply(d+n,k->if k==i then 1 else 0);
 g:=join(apply(n,i->e(d+i)),flatten apply(d,j->apply(n,i->e j-e(d+i))));
 f:=numColumns first fourierMotzkin transpose matrix g;
 assert(f==d+2^n-1); <<"d="<<d<<" n="<<n<<" facets "<<f<<" OK"<<endl;);
scan({(2,2),(3,2),(4,2),(3,3),(4,3),(4,4),(5,4)},x->facetTest x);
-- McKay ranks: M = B_i tensor A over k[a,b]
ranks=(n,i,gensI)->(
 R:=QQ[u,v,a,b];
 J:=ideal(a^i-u*b^(n-i),b^(n-i+1)-v*a^(i-1),a*b-u*v)+ideal apply(gensI,g->g(u,v));
 -- keep the part supported at the origin, then present M by its two multiplication matrices
 J=saturate(J,saturate(J,ideal vars R)); Q:=R/J; bs:=basis Q; N:=numColumns bs;
 mat:=f->sub(matrix entries last coefficients(f*bs,Monomials=>bs),QQ);
 X:=mat a_Q; Y:=mat b_Q; S:=QQ[z_1,z_2];
 M:=coker((z_1*id_(S^N)-sub(X,S))|(z_2*id_(S^N)-sub(Y,S)));
 k0:=coker vars S; be:=apply(3,j->degree Tor_j(k0,M));
 l:=x->degree(ideal(x)+ideal apply(gensI,g->g(u,v))+ideal(a,b));
 g:=l(u*v); c:=l v; r:=l u;
 assert(be=={g,g+c+r,c+r}); <<toString(n,i)<<" betti "<<toString be<<" OK"<<endl;);
scan({(5,2,{(u,v)->u^3,(u,v)->v^2}),(5,3,{(u,v)->u^2+v^2,(u,v)->u*v}),(4,2,{(u,v)->u^2+v^3,(u,v)->v^4}),(6,3,{(u,v)->u^3,(u,v)->u*v,(u,v)->v^3})},x->ranks x);
exit 0
