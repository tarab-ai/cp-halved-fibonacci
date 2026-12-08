import json, sys, os, shutil
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from conv import encode, lean_list
from sim import mk, pieces
OUT=os.environ.get('LEVELS_OUT', os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../lean/Levels'))
PIECE=1500
def tl(SL): return '[' + ', '.join(f'({p}, {c}, {m})' for p,c,m in SL) + ']'
def lo_(SL,n):
    acc=n
    for p,c,m in SL: acc=max(acc,(max(p*n-m,0)+c-1)//c)
    return acc
HDR="""namespace IndexCert.Levels

set_option maxRecDepth 100000
set_option maxHeartbeats 0
"""
def instance(L, name, N, CAPexpr, CAPval, certfile):
    """Write States and pieces for one refutation; return (module names, theorem names)."""
    t=L['tag']; P,C=L['P'],L['C']
    xs=encode(certfile); ps,ss=pieces(xs, mk(L['D'],P,C,N,L['SLs'],CAPval), PIECE)
    d=f"{OUT}/{t}/{name}"; os.makedirs(d,exist_ok=True)
    pre=f"{t}_{name}"
    st=f"import Levels.{t}.Defs\n\n{HDR}\n"+''.join(f"def E_{pre}_{j+1} : Nat := 0x{E:x}\n\n" for j,E in enumerate(ss))+"end IndexCert.Levels\n"
    open(f"{d}/States.lean",'w').write(st)
    mods=[]; 
    for j,pc in enumerate(ps):
        Ein='0' if j==0 else f'E_{pre}_{j}'
        if j==len(ps)-1:
            thm=f"theorem go_{pre} : go DM_{t} {P} {C} {N} LOT_{t} {CAPexpr} cert_{pre}_{j} {Ein} [] = true := by\n  decide +kernel"
        else:
            thm=f"theorem run_{pre}_{j} : run DM_{t} {P} {C} {N} LOT_{t} {CAPexpr} cert_{pre}_{j} {Ein} [] =\n    some (E_{pre}_{j+1}, []) := by\n  decide +kernel"
        open(f"{d}/P{j}.lean",'w').write(f"import Levels.{t}.{name}.States\n\n{HDR}\nnoncomputable def cert_{pre}_{j} : List Nat := {lean_list(pc)}\n\n{thm}\n\nend IndexCert.Levels\n")
        mods.append(f"Levels.{t}.{name}.P{j}")
    return mods, pre, len(ps), len(xs)
def gen(spec, only=None):
    prev_chain=None; out_tags=[]
    for L in spec:
        t=L['tag']; P,C,N,M=L['P'],L['C'],L['N'],L['M']; SL=L['SLs']
        if only and t not in only:
            prev_chain=t; continue
        shutil.rmtree(f"{OUT}/{t}",ignore_errors=True); os.makedirs(f"{OUT}/{t}")
        LOT=0
        for n in range(N+1): LOT|=lo_(SL,n)<<(20*n)
        exc=L['exc']
        open(f"{OUT}/{t}/Defs.lean",'w').write(f"""import IndexDefs

/-! Level {t}: the differences {L['D']} and the ratio {C}/{P}.  The certificates show that
there is no node of depth {N}, and that every node of depth `n < {N}` has
`{P} n ≤ {C} x n + {M}` ({len(exc)} depths need their own certificate). -/

{HDR}
def D_{t} : List Nat := {L['D']}
def SLs_{t} : List (Nat × Nat × Nat) := {tl(SL)}
/-- Lower ends of the domains, packed in 20-bit fields. -/
def LOT_{t} : Nat := 0x{LOT:x}
theorem lot_{t} : lotOK LOT_{t} SLs_{t} {N} = true := by decide +kernel
/-- The differences as a bit mask. -/
def DM_{t} : Nat := 0x{sum(1<<d for d in L['D']):x}
theorem dm_{t} : DM_{t} = mask D_{t} := by decide +kernel
theorem w_{t} : widthOK {P} {C} {N} LOT_{t} = true := by decide +kernel
/-- Depths with their own certificate. -/
def exc_{t} : List Nat := {exc}
theorem psi_{t} : (List.range {N}).all
    (fun n => decide ({P} * n ≤ {C} * lo SLs_{t} n + {M}) || exc_{t}.contains n) = true := by
  decide +kernel

end IndexCert.Levels
""")
        mods=[]; lines=[]
        m_mods,pre,k,nx=instance(L,'m',N,f"(hi {P} {C} {N})",None,L['cert'])
        mods+=m_mods; total=nx
        vs=[f"  have v0 := valid_zero D_{t} {P} {C} {N} LOT_{t} (hi {P} {C} {N})"]+[f"  have v{j+1} := valid_run setup_{t} _ run_{pre}_{j} v{j}" for j in range(k-1)]
        lines.append(f"theorem nonode_{t} : ∀ x, ¬ Node D_{t} {P} {C} x {N} := by\n"+'\n'.join(vs)+f"\n  exact no_node_of_valid_hi setup_{t} _ go_{pre} v{k-1}\n")
        excthms=[]
        for n in exc:
            CAPv=max(P*n-M-1,0)//C; capx=f"(({P} * {n} - {M} - 1) / {C})"
            e_mods,pre,k,nx=instance(L,f"d{n}",n,capx,CAPv,f"{L['excdir']}/{t}_d{n}.cert")
            mods+=e_mods; total+=nx
            vs=[f"  have S := setup_{t}.mono (show {n} ≤ {N} by norm_num)",f"  have v0 := valid_zero D_{t} {P} {C} {n} LOT_{t} {capx}"]+[f"  have v{j+1} := valid_run S _ run_{pre}_{j} v{j}" for j in range(k-1)]
            lines.append(f"theorem exc_{t}_{n} : ∀ x, Node D_{t} {P} {C} x {n} → x {n} ≤ ({P} * {n} - {M} - 1) / {C} → False := by\n"+'\n'.join(vs)+f"\n  exact no_node_of_valid S _ go_{pre} v{k-1}\n")
            excthms.append(f"exc_{t}_{n}")
        # hSL
        prevs=L['prev']
        if prevs:
            hsl=(f"theorem hSL_{t} : ∀ t ∈ SLs_{t}, SL D_{t} t.1 t.2.1 t.2.2 := by\n  intro t ht\n  simp only [SLs_{t}, List.mem_cons, List.not_mem_nil, or_false] at ht\n  rcases ht with {' | '.join(['rfl']*len(prevs))}\n"
                 + '\n'.join(f"  · exact SL.subset (by decide) sl_{p}" for p in prevs))
        else:
            hsl=f"theorem hSL_{t} : ∀ t ∈ SLs_{t}, SL D_{t} t.1 t.2.1 t.2.2 := by simp [SLs_{t}]"
        if excthms:
            hexc=(f"theorem excAll_{t} : ∀ n ∈ exc_{t}, ∀ x, Node D_{t} {P} {C} x n → x n ≤ ({P} * n - {M} - 1) / {C} → False := by\n"
                  f"  intro n hn\n  simp only [exc_{t}, List.mem_cons, List.not_mem_nil, or_false] at hn\n  rcases hn with {' | '.join(['rfl']*len(excthms))}\n"
                  + '\n'.join(f"  · exact {e}" for e in excthms))
        else:
            hexc=f"theorem excAll_{t} : ∀ n ∈ exc_{t}, ∀ x, Node D_{t} {P} {C} x n → x n ≤ ({P} * n - {M} - 1) / {C} → False := by\n  simp [exc_{t}]"
        imports=["import IndexCert"]+([f"import Levels.{prev_chain}.Chain"] if prev_chain else [])+[f"import {m}" for m in mods]
        chain='\n'.join(imports)+f"""

/-! Level {t}: from the certificates to the bounded-excess theorem `sl_{t}`. -/

{HDR}
{hsl}

theorem setup_{t} : Setup D_{t} {P} {C} {N} SLs_{t} DM_{t} LOT_{t} :=
  ⟨dm_{t} ▸ tb_mask' D_{t}, lot_eq lot_{t}, by norm_num, hSL_{t}, by decide, w_{t}⟩

{chr(10).join(lines)}
{hexc}

/-- Bounded excess for level {t}: `{P} (b - a) ≤ {C} (s b - s a) + {M}`. -/
theorem sl_{t} : SL D_{t} {P} {C} {M} :=
  sl_level_exc (by norm_num) hSL_{t} (by decide) nonode_{t} exc_{t} excAll_{t} psi_{t}

end IndexCert.Levels
"""
        open(f"{OUT}/{t}/Chain.lean",'w').write(chain)
        prev_chain=t
        print(t,'instances',1+len(exc),'steps',total,flush=True)
if __name__=='__main__':
    spec=json.load(open(sys.argv[1])); gen(spec, sys.argv[2:] or None)
