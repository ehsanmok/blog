-- Independent check, straight from the definition: universal deformation of the source ->
-- divide branch restrictions by P,Q -> saturate by P0*Q0 -> specialize the source.
-- The determinantal formula is NOT used to build the ideal; it is only compared at the end.
-- Deformation monomials divisible by uv or by z vanish on both branches, so only pure powers matter.
hfun=(es,N)->(L:={1_(ring first es)};for n from 1 to N do L=append(L,sum for i from 1 to min(n,#es) list (-1)^(i-1)*es#(i-1)*L#(n-i));L);
-- fu#j, fv#j = coefficient lists (index=power) of F_j on the two branches, entries in QQ[t0]
test=(name,fu,fv,c,r,p,q)->(
 d:=#fu; M:=1+(c-1)+(r-1);
 A:=QQ[xx_0..xx_(d*M-1),yy_0..yy_(p+q)];
 T0:=j->A_(j*M); U:=(j,k)->A_(j*M+k); V:=(j,k)->A_(j*M+c-1+k);
 ea:=i->A_(d*M+i-1); fa:=i->A_(d*M+p+i-1); tt:=A_(d*M+p+q);
 P:=i->if i==p then 1_A else (-1)^(p-i)*ea(p-i);
 Q:=i->if i==q then 1_A else (-1)^(q-i)*fa(q-i);
 s:=map(A,ring fu#0#0,{tt});
 remd:=(co,PP,n)->(mu:=new MutableList from co;for k from 0 to #co-1-n do(i:=#co-1-k;x:=mu#i;for l from 0 to n do mu#(i-n+l)=mu#(i-n+l)-x*PP(l));take(toList mu,n));
 eqs:=flatten for j to d-1 list (
  cu:=for k from 0 to #(fu#j)-1 list (s((fu#j)#k)+(if k==0 then T0 j else if k<c then U(j,k) else 0_A));
  cv:=for k from 0 to #(fv#j)-1 list (s((fv#j)#k)+(if k==0 then T0 j else if k<r then V(j,k) else 0_A));
  join(remd(cu,P,p),remd(cv,Q,q)));
 -- each low coefficient occurs linearly with coefficient 1 in its own remainder: solve exactly
 sub0:=new MutableList from gens A;
 for j to d-1 do (b0:=j*(p+q);
  for k from 1 to p-1 do sub0#(j*M+k)=U(j,k)-eqs#(b0+k);
  for k from 1 to q-1 do sub0#(j*M+c-1+k)=V(j,k)-eqs#(b0+p+k);
  sub0#(j*M)=T0 j-eqs#b0);
 el:=map(A,A,toList sub0);
 eqs2:=apply(eqs,x->el x);
 elim:=for j to d-1 list (j*(p+q)); 
 assert all(flatten for j to d-1 list join(for k from 0 to p-1 list eqs2#(j*(p+q)+k),for k from 1 to q-1 list eqs2#(j*(p+q)+p+k)),x->x==0);
 I0:=ideal for j to d-1 list eqs2#(j*(p+q)+p);
 graph:=ideal for i to d*M-1 list A_i-sub0#i;
 s0:=saturate(saturate(I0,P 0),Q 0);
 ne:=d*(p+q-1);
 raw:=dim(A/I0)-ne; ds:=dim(A/s0)-ne;
 sat:=s0+graph;
 B:=QQ[t,zz_1..zz_(p+q)];
 mp:=map(B,A,join(toList(d*M:0_B),for i from 1 to p+q list B_i,{B_0}));
 fib:=trim mp sat;
 h:=hfun(for i from 1 to p list B_i,c);k:=hfun(for i from 1 to q list B_(p+i),r);
 sB:=map(B,ring fu#0#0,{B_0});
 J:=minors(2,matrix for j to d-1 list {sB((fu#j)#c),sB((fv#j)#r)});
 pred:=trim(ideal join(for i from c-p+1 to c list h#i,for i from r-q+1 to r list k#i)+J*ideal(h#(c-p)*k#(r-q)));
 len:=x->degree(B/(fib+ideal(B_0-x)));
 ex:=d*M-(d-1)*(p+q)+1;
 <<toString(name,(c,r,p,q),"raw/sat dim",raw,ds,"expected",ex,"fibre=formula",fib==pred,"lengths t=0,1",len 0,len 1)<<endl<<flush;
 assert(fib==pred and ds==ex);
 );
K0=QQ[t0];z=0_K0;o=1_K0;tz=t0;
pw=(n,x)->append(toList(n:z),x);
-- rectangles (u^c,v^r): non-Cartier
rect=(c,r,p,q)->test("(u^c,v^r)",{pw(c,o),pw(c,z)},{pw(r,z),pw(r,o)},c,r,p,q);
rect(2,2,1,1);rect(3,2,1,1);rect(3,2,2,1);rect(3,3,2,1);rect(3,3,2,2);rect(4,3,2,2);
-- (u^c+v^r, uv): Cartier
car=(c,r,p,q)->test("(u^c+v^r,uv)",{pw(c,o),pw(c,z)},{pw(r,o),pw(r,z)},c,r,p,q);
car(2,2,1,1);car(3,2,2,1);car(3,3,2,2);
-- higher-order branch tails: F1=u^3+2u^4+v^2-v^3, F2=3u^4+v^3+(mixed)
test("tails Cartier",{{z,z,z,o,2*o},{z,z,z,z,3*o}},{{z,z,o,-o},{z,z,z,o}},3,2,2,1);
test("tails nonCartier",{{z,z,z,o,2*o},{z,z,z,2*o,3*o}},{{z,z,o,-o},{z,z,-o,2*o}},3,2,2,1);
-- Theorem B family I_t=(u^L+v^L,u^l v^l+t v^L), whole family over QQ[t]
fam=(L,p,q)->test("family",{pw(L,o),pw(L,z)},{pw(L,o),pw(L,tz)},L,L,p,q);
fam(2,1,1);fam(3,1,1);fam(3,2,1);fam(3,2,2);
test("t^2",{pw(3,o),pw(3,z)},{pw(3,o),pw(3,tz^2)},3,3,2,1);
-- Theorem B family I_t=(u^L+v^L,u^l v^l+t v^L), whole family over QQ[t]
fam=(L,p,q)->test("family",{pw(L,o),pw(L,z)},{pw(L,o),pw(L,tz)},L,L,p,q);
fam(4,2,1);fam(4,2,2);fam(5,2,2);
-- ambient dimension 3 and 4
test("d=3 rect",{pw(2,o),pw(2,z),pw(2,z)},{pw(2,z),pw(2,o),pw(2,z)},2,2,1,1);
test("d=3 family",{pw(2,o),pw(2,z),pw(2,z)},{pw(2,o),pw(2,tz),pw(2,tz)},2,2,1,1);
test("d=3 family",{pw(3,o),pw(3,z),pw(3,z)},{pw(3,o),pw(3,tz),pw(3,tz^2)},3,3,2,1);
test("d=4 rect",{pw(2,o),pw(2,z),pw(2,z),pw(2,z)},{pw(2,z),pw(2,o),pw(2,z),pw(2,z)},2,2,1,1);
