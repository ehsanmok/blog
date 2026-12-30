"""Draws the blog's sky: the E8 root system in the Coxeter plane, and the hill
y^2 = x^3 - x turned a quarter. Writes the SVGs in ../../assets.

Run: python3 e8_sky.py   (needs numpy)

The 240 roots have 6720 nearest-neighbour edges. The Coxeter element has order
30 and acts on the plane as a rotation, so each SVG stores 224 edges and 8 dots,
and repeats them 30 times.
"""
import numpy as np, itertools, math, os
R=[]
for i,j in itertools.combinations(range(8),2):
    for a in(1,-1):
        for b in(1,-1):
            v=np.zeros(8);v[i]=a;v[j]=b;R.append(v)
for s in itertools.product((.5,-.5),repeat=8):
    if sum(x<0 for x in s)%2==0:R.append(np.array(s))
R=np.array(R); assert len(R)==240 and np.allclose((R**2).sum(1),2)
# simple roots (Bourbaki)
S=np.zeros((8,8)); S[0]=[.5,-.5,-.5,-.5,-.5,-.5,-.5,.5]; S[1,:2]=1
for k in range(2,8): S[k,k-2]=-1;S[k,k-1]=1
C=np.rint(S@S.T).astype(int); assert round(np.linalg.det(C))==1
cox=np.eye(8)
for a in S: cox=cox@(np.eye(8)-np.outer(a,a))
P=np.eye(8);o=0
while True:
    P=P@cox;o+=1
    if np.allclose(P,np.eye(8)):break
assert o==30
w,V=np.linalg.eig(cox); k=np.argmin(abs(w-np.exp(2j*np.pi/30))); assert abs(w[k]-np.exp(2j*np.pi/30))<1e-9
u=V[:,k]; x=u.real; y=u.imag
assert abs(x@y)<1e-9 and abs(x@x-y@y)<1e-9
p=np.stack([R@x,R@y],1); p/=np.hypot(*p.T).max()
# cox (orthogonal) acts on plane as rotation by 12 deg
rad=np.hypot(*p.T); rings=sorted(set(np.round(rad,6))); cnt=[int((abs(rad-r)<1e-5).sum()) for r in rings]
assert cnt==[30]*8
G=np.rint(R@R.T); E=[(i,j) for i in range(240) for j in range(i+1,240) if G[i,j]==1]; assert len(E)==6720
perm=np.array([np.argmin(((R-r@cox.T)**2).sum(1)) for r in R]); assert sorted(perm)==list(range(240))
seen=set();orb=[]
for e in E:
    if e in seen: continue
    c=e;n=0
    while c not in seen:
        seen.add(c);n+=1;a,b=perm[c[0]],perm[c[1]];c=(min(a,b),max(a,b))
    assert n==30; orb.append(e)
assert len(orb)==224
# rotation really is +-12 degrees
a0=np.arctan2(p[0,1],p[0,0]);a1=np.arctan2(p[perm[0],1],p[perm[0],0]); assert np.isclose(np.degrees((a1-a0)%(2*np.pi))%12,0,atol=1e-6) or np.isclose(np.degrees((a1-a0)%(2*np.pi))%12,12,atol=1e-6)
rot=np.arctan2(p[np.argmax(rad),1],p[np.argmax(rad),0])
c,s=np.cos(-rot+np.pi/2),np.sin(-rot+np.pi/2); p=p@np.array([[c,s],[-s,c]])
ring=[int(np.argmin(abs(np.array(rings)-r))) for r in rad]
P=p.tolist()

def lerp(stops,t):
    for (a,c),(b,d) in zip(stops,stops[1:]):
        if t<=b:
            u=(t-a)/(b-a)
            return '#%02x%02x%02x'%tuple(round(int(c[i:i+2],16)*(1-u)+int(d[i:i+2],16)*u) for i in(1,3,5))
    return stops[-1][1]

def e8(stops,dot,width,opacity,r_dot):
    bands={}
    for a,b in orb:
        (x1,y1),(x2,y2)=P[a],P[b]
        k=min(5,int(6*math.hypot((x1+x2)/2,(y1+y2)/2)))
        bands.setdefault(k,[]).append('M%.1f %.1fL%.1f %.1f'%(1000*x1,1000*y1,1000*x2,1000*y2))
    s='<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" width="2024" height="2024" viewBox="-1012 -1012 2024 2024"><defs><g id="w" fill="none" stroke-width="%s" stroke-opacity="%s">'%(width,opacity)
    for k in sorted(bands,reverse=True): s+='<path stroke="%s" d="%s"/>'%(lerp(stops,(k+.5)/6),''.join(bands[k]))
    s+='</g><g id="d" fill="%s">'%dot
    for r in range(8):
        i=ring.index(r); s+='<circle cx="%.1f" cy="%.1f" r="%s"/>'%(1000*P[i][0],1000*P[i][1],r_dot)
    s+='</g></defs>'
    for n in 'wd': s+=''.join('<use xlink:href="#%s" transform="rotate(%d)"/>'%(n,12*j) for j in range(30))
    return s+'</svg>\n'

def hill(fill,line,squash=1,U=130,W=2600,H=900):
    """Open branch of y^2 = x^3 - x with the x axis pointing down."""
    f=lambda x: math.sqrt(max(0,x**3-x))
    X=1.0
    while U*f(X)<W/2+20: X+=.01
    n=60; xs=[1+(X-1)*(i/n)**2 for i in range(n+1)]
    right=[(W/2+U*f(x),2+squash*U*(x-1)) for x in xs]
    left=[(W-a,b) for a,b in right[:0:-1]]
    d='M'+'L'.join('%.1f %.1f'%q for q in left+right)
    return '<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d"><path fill="%s" d="%sL%d %dL-20 %dZ"/><path fill="none" stroke="%s" stroke-width="1.4" d="%s"/></svg>\n'%(W,H,W,H,fill,d,W+20,H,H,line,d)

out=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','assets')
def save(name,s):
    with open(os.path.join(out,name),'w') as fh: fh.write(s)
INK,PAPER,NIGHT='#1a1d3f','#ffffff','#14163c'
save('e8-day.svg',e8([(0,'#ffffff'),(.3,'#fff4e4'),(.6,'#d67f9f'),(1,'#5f66b0')],'#4a4e86',1.8,.36,4.5))
save('e8-night.svg',e8([(0,'#fff3c8'),(.3,'#ffcdb6'),(.6,'#e7a3cb'),(1,'#8fb8f0')],'#f3ecff',1.8,.3,4.5))
save('e8-halo-day.svg',e8([(0,'#ffffff'),(1,'#ffffff')],'#ffffff',1.3,.09,2.2))
save('e8-halo-night.svg',e8([(0,'#ffd9e6'),(1,'#a9c4ff')],'#c9d2ff',1.2,.045,2))
save('hill-day.svg',hill(PAPER,INK)); save('hill-night.svg',hill(NIGHT,'#f0c9d8'))
save('ridge-day.svg',hill(PAPER,INK,.28)); save('ridge-night.svg',hill(NIGHT,'#f0c9d8',.28))
