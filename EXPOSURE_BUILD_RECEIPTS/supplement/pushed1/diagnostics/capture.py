"""Preserve participant code unchanged. Generate a separate replay that serializes success events."""
from pathlib import Path
import hashlib,sys
src=(Path(__file__).resolve().parent/'submitted.py').read_text()
def change(a,b):
 global src
 if src.count(a)!=1:raise ValueError(a)
 src=src.replace(a,b)
change('W.add(F(y,M))','print(n,h,Q,b,y,sep="|"); W.add(F(y,M))')
change('w+=1','print(n,n+1,Q,(),x,sep="|"); w+=1')
if sys.argv[1:]==['--extra']:change('361,529','361,512,529')
elif len(sys.argv)!=1:raise ValueError('arguments')
print(src)
