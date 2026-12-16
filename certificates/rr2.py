import sys,runpy
import reround
orig=reround.reround
reround.reround=lambda V,c,E,D,z,bits_list=None: orig(V,c,E,D,z,bits_list=(14,16,18,20,22,24,28,32,40))
sys.argv=sys.argv[1:]
g=runpy.run_path('/home/claude/ell/reround.py',init_globals={},run_name='__notmain__')
