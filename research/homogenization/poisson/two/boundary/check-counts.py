from fractions import Fraction as F
from math import factorial as fact
def coefficient(m):
 total=0
 for i in range(m+1):
  for j in range(m-i+1):
   r=m-i-j
   a,b,c=sorted((i,j,r),reverse=True)
   total+=F(3*((a-b)%2)*(b==c)-(a-b),fact(i)*fact(j)*fact(r))
 return total
assert [coefficient(m) for m in range(7)]==[0,6,-3,-3,F(1,2),-F(23,10),-F(39,40)]
assert 3*F(3**7,fact(7))*F(8,5)<F(21,10)
print("Three-slot coefficients and tail passed")
