-- n axes in A^d: closure from definition vs toric prediction and fibre prediction
hfun=(es,N)->(L:={1_(ring first es)};for n from 1 to N do L=append(L,sum for i from 1 to min(n,#es) list (-1)^(i-1)*es#(i-1)*L#(n-i));L);
-- a : d x n integer/QQ[t0] coefficient matrix (list of lists), F_j|_i = a_ji x^{c_i} ; cs, ps lists
K0=QQ[t0];
testN=(a,cs,ps)->(
 d:=#a;n:=#cs; off:=accumulate(plus,0,ps);
 A:=QQ[tt_(1,1)..tt_(d,n),ee_0..ee_(sum ps-1),t];
 -- tt_(j,i) = free coefficient of x_i^{p_i} in F_j ; lower coeffs eliminated as in the paper
 E:=i->for k from 0 to ps#i-1 list A_(d*n+(if i==0 then 0 else sum take(ps,i))+k);
 aA:=j->i->sub((1_K0*(a#j#i)),{t0=>A_(d*n+sum ps)});
 P:=i->(es:=E i; for k from 0 to ps#i list if k==ps#i then 1_A else (-1)^(ps#i-k)*es#(ps#i-k-1));
 quo0:=(co,pp)->(mu:=new MutableList from co;nn:=#pp-1;q:=0_A;for k from 0 to #co-1-nn do(i:=#co-1-k;x:=mu#i;q=x;for l from 0 to nn do mu#(i-nn+l)=mu#(i-nn+l)-x*pp#l);q);
 al:=(j,i)->quo0(for k from 0 to cs#i list (if k==cs#i then (aA j) i else 0_A)+(if k==ps#i then tt_(j+1,i+1)_A else 0_A),P i);
 P0:=i->(P i)#0;
 raw:=ideal flatten for j to d-1 list for i from 1 to n-1 list P0(0)*al(j,0)-P0(i)*al(j,i);
 sat:=raw; scan(n,i->sat=saturate(sat,P0 i));
 rk:=ideal flatten flatten flatten for j to d-1 list for k from j+1 to d-1 list for i to n-1 list for l from i+1 to n-1 list al(j,i)*al(k,l)-al(j,l)*al(k,i);
 assert(sat==raw+rk);
 B:=QQ[t,ff_0..ff_(sum ps-1)];
 -- impose source fixed: tt=0 and full divisibility P_i | x^{c_i}
 mp:=map(B,A,join(toList(d*n:0_B),for k to sum ps-1 list B_(k+1),{B_0}));
 Eb:=i->for k from 0 to ps#i-1 list B_(1+(if i==0 then 0 else sum take(ps,i))+k);
 H:=for i to n-1 list hfun(Eb i,cs#i);
 div:=ideal flatten for i to n-1 list for k from cs#i-ps#i+1 to cs#i list (H#i)#k;
 fib:=trim(mp sat+div);
 sb:=map(B,K0,{B_0}); aB:=matrix apply(d,j->apply(n,i->sb promote(a#j#i,K0)));
 pred:=div+ideal flatten flatten for i to n-1 list for l from i+1 to n-1 list flatten entries(gens minors(2,submatrix(aB,{i,l}))*(H#i)#(cs#i-ps#i)*(H#l)#(cs#l-ps#l));
 assert(fib==trim pred);
 len:=x->degree(B/(fib+ideal(B_0-x)));
 cnt:=x->(m:=sub(sub(aB,{B_0=>x_B}),QQ); sum(subsets n,F->if #F<2 or rank submatrix(m,F)==1 then product(n,i->if member(i,F) then binomial(cs#i-1,ps#i-1) else binomial(cs#i-1,ps#i)) else 0));
 assert(len 0==cnt 0 and len 1==cnt 1);
 <<toString(a,cs,ps)<<" dim cone+e's "<<dim(A/sat)<<" lengths "<<toString(len 0,len 1)<<" OK"<<endl<<flush;
 );
testN({{1,0},{0,1}},{3,3},{2,1});
testN({{1,0,0},{0,1,0},{0,0,1}},{2,2,2},{1,1,1});
testN({{1,1,1},{0,t0,0},{0,0,t0}},{2,2,2},{1,1,1});
testN({{1,1,1},{0,t0,0},{0,0,0}},{3,2,3},{1,1,2});
testN({{1,1,1},{0,t0,2*t0},{0,0,t0^2}},{3,3,2},{2,1,1});
testN({{1,1,0},{0,0,1},{0,t0,0}},{3,3,3},{2,1,1});
testN({{1,1,1,1},{0,t0,t0,1},{0,0,0,t0},{0,0,0,0}},{2,2,2,2},{1,1,1,1});
