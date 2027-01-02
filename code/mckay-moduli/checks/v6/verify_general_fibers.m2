T=QQ[x,y];
count=0;
for r from 2 to 6 do for c from 2 to 6 do (
    I=ideal(x^r,y^c,x^(r-1)*y^(c-1));
    assert(degree(T/I)==r*c-1);
    assert(numcols basis(T/I)==r*c-1);
    count=count+1;
    print(r,c,degree(T/I));
    );
print("rectangular fibers checked");print count;
-- General complete intersections: derive the fiber directly from restrictions.
fiberFor=(f0,g0)->(
    fx=sub(f0,{y=>0_T});fy=sub(f0,{x=>0_T});
    gx=sub(g0,{y=>0_T});gy=sub(g0,{x=>0_T});
    d=(fx//x)*(gy//y)-(gx//x)*(fy//y);
    ideal(fx,fy,gx,gy,d)
    );
F1=fiberFor(x^2+y^2,x*y);
assert(F1==ideal(x^2,y^2));
assert(degree(T/F1)==4);
F2=fiberFor(x^2+y^3,x*y);
assert(F2==ideal(x^2,y^3));
assert(degree(T/F2)==6);
assert(degree(T/ideal(x^2+y^3,x*y))==5);
print("nonmonomial fibers: lengths 4 and 6; source lengths 4 and 5");
print("ALL GENERAL FIBER CHECKS PASSED");
