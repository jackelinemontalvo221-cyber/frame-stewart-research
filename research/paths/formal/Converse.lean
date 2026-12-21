module

public import Endpoints

@[expose] public section

/-!
# Realizing an arbitrary admissible midpoint

A code lists each auxiliary peg and its tower size in order of
increasing bottom rank. The parameter t is two less than the level.
We construct the path by parking the first tower, deleting its peg,
and lifting the recursively constructed moves under the parked disks.
-/

namespace Hanoi.Replay.Converse
open Essential Budget Propagation FirstSplit Metric Arranged Endpoints

set_option autoImplicit false

variable {n p q i t u k : Nat} {P X : Fin (i+3)} {m : Fin n}
  {xs : List (Move n (i+3))}

/-- Peg labels and lengths, with disk ranks suppressed. -/
def code (cs : List (Column n p)) : List (Fin p × Nat) :=
  cs.map (fun a => (a.peg, a.disks.length))

/-- There is one part for each auxiliary peg. The number of later parts
is the effective peg count minus three for this part. -/
structure Admissible (i n t : Nat) (P X : Fin (i+3))
    (parts : List (Fin (i+3) × Nat)) : Prop where
  ne : P ≠ X
  count : parts.length = i+1
  total : (parts.map Prod.snd).sum + 1 = n
  distinct : (parts.map Prod.fst).Nodup
  safe : ∀ a ∈ parts, a.1 ≠ P ∧ a.1 ≠ X
  sizes : ∀ l a r, parts = l ++ a :: r →
    start r.length (t+1) ≤ a.2 ∧ a.2 ≤ start r.length (t+2)

theorem Admissible.ofExact {cs : List (Column n (i+3))} {c : Board n (i+3)}
    (ne : P ≠ X) (pos : 0 < n) (ord : Ordered cs n t c) (ex : Exact cs P X c) :
    Admissible i n t P X (code cs) := by
  refine ⟨ne, ?_, ?_, ?_, ?_, ?_⟩
  · have h := congrArg List.length ord.indices
    simpa [code] using h
  · have h := congrArg List.length (Endpoints.ranks ord)
    simp only [List.length_map, List.length_range, listed, List.length_flatMap] at h
    simp only [code, List.map_map, Function.comp_def]
    omega
  · simpa [code, Function.comp_def] using ex.distinct
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (ex.pegs b.peg).mp (List.mem_map_of_mem hb)
  · intro l a r eq
    obtain ⟨left,tail,rfl,rfl,rest⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨b,right,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp rest
    have indices := congrArg List.reverse ord.indices
    simp only [List.map_append, List.map_cons, List.reverse_append, List.reverse_cons,
      List.reverse_reverse, List.append_assoc, List.singleton_append] at indices
    have len := congrArg List.length indices
    simp only [List.length_append, List.length_cons, List.length_reverse, List.length_map,
      List.length_range] at len
    have id := congrArg (fun l : List Nat => l[right.length]?) indices
    simp only [List.getElem?_append_right (by simp : (right.map Column.index).reverse.length ≤
      right.length), List.length_reverse, List.length_map, Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_range (by omega : right.length < i+3-2)] at id
    have inside := ord.columns b (by simp)
    simpa only [List.length_map, Option.some.inj id] using inside.2.2.2

variable {Y A B : Fin (i+4)} {ps : List (Fin (i+4) × Nat)}

private def dropPeg (Y : Fin (i+4)) (a : Fin (i+4) × Nat) :
    Fin (i+3) × Nat := (omitPeg Y a.1, a.2)

private theorem omit_ne {R Z : Fin (i+4)} (ry : R ≠ Y) (zy : Z ≠ Y) (ne : R ≠ Z) :
    omitPeg Y R ≠ omitPeg Y Z := by
  intro eq
  have same := congrArg (liftPeg Y) eq
  rw [lift_omit _ _ ry, lift_omit _ _ zy] at same
  contradiction

private theorem away (h : Admissible (i+1) n t A B ((Y,u)::ps))
    (a : Fin (i+4) × Nat) (ha : a ∈ ps) : a.1 ≠ Y :=
  fun e => (List.nodup_cons.mp h.distinct).1 (List.mem_map.mpr ⟨a,ha,e⟩)

private theorem reduce (h : Admissible (i+1) (u+k) t A B ((Y,u)::ps)) :
    Admissible i k t (omitPeg Y A) (omitPeg Y B) (ps.map (dropPeg Y)) := by
  obtain ⟨ya,yb⟩ := h.safe _ List.mem_cons_self
  refine ⟨omit_ne ya.symm yb.symm h.ne, ?_, ?_, ?_, ?_, ?_⟩
  · have len := h.count
    simp only [List.length_cons] at len
    rw [List.length_map]
    omega
  · have total := h.total
    simp only [List.map_cons, List.sum_cons] at total
    rw [List.map_map]
    change (ps.map Prod.snd).sum + 1 = k
    omega
  · rw [List.map_map]
    have pair := List.pairwise_map.mp (List.nodup_cons.mp h.distinct).2
    exact List.pairwise_map.mpr (pair.imp_of_mem (fun ha hb ne =>
      omit_ne (away h _ ha) (away h _ hb) ne))
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨ba,bb⟩ := h.safe b (List.mem_cons_of_mem _ hb)
    exact ⟨omit_ne (away h b hb) ya.symm ba, omit_ne (away h b hb) yb.symm bb⟩
  · intro l a r eq
    obtain ⟨left,tail,rfl,rfl,rest⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨b,right,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp rest
    simpa only [List.length_map, dropPeg] using h.sizes ((Y,u)::left) b right rfl

private theorem peel {parts : List (Fin (i+4) × Nat)}
    (h : Admissible (i+1) n t A B parts) :
    ∃ u k Y ps, parts = (Y,u)::ps ∧ n = u+k ∧
      start (i+1) (t+1) ≤ u ∧ u ≤ start (i+1) (t+2) ∧
      Admissible i k t (omitPeg Y A) (omitPeg Y B) (ps.map (dropPeg Y)) := by
  cases parts with
  | nil => have := h.count; simp at this
  | cons a ps =>
    obtain ⟨Y,u⟩ := a
    let k := (ps.map Prod.snd).sum + 1
    have total := h.total
    simp only [List.map_cons, List.sum_cons] at total
    have nk : n = u+k := by dsimp [k]; omega
    subst n
    have len : ps.length = i+1 := Nat.succ.inj h.count
    have bounds := h.sizes [] (Y,u) ps rfl
    rw [len] at bounds
    exact ⟨u,k,Y,ps,rfl,rfl,bounds.1,bounds.2,reduce h⟩

private theorem single {parts : List (Fin 3 × Nat)} {R Z : Fin 3}
    (h : Admissible 0 n t R Z parts) :
    ∃ u Y, parts = [(Y,u)] ∧ n = u+1 ∧ t+1 ≤ u ∧ u ≤ t+2 := by
  obtain ⟨⟨Y,u⟩,rfl⟩ := List.length_eq_one_iff.mp h.count
  have bounds := h.sizes [] (Y,u) [] rfl
  simp only [List.length_nil, start] at bounds
  exact ⟨u,Y,rfl,by simpa using h.total.symm,bounds⟩

variable {parts : List (Fin (i+3) × Nat)}

/-- The range of the sum follows from the component bounds. -/
theorem Admissible.cell (h : Admissible i n t P X parts) :
    start i (t+2) ≤ n ∧ n ≤ start i (t+3) := by
  induction i generalizing n with
  | zero =>
    obtain ⟨_,_,_,rfl,_,_⟩ := single h
    rw [start, start]
    omega
  | succ i ih =>
    obtain ⟨u,k,Y,ps,rfl,rfl,lo,hi,rest⟩ := peel h
    obtain ⟨a,b⟩ := ih rest
    constructor
    · rw [start]; exact Nat.add_le_add lo a
    · rw [start]; exact Nat.add_le_add hi b

private theorem double (t n : Nat) : 2^(t+1)*n = 2*(2^t*n) := by
  rw [Nat.pow_succ]
  ac_rfl

private theorem split_price
    (lo : start (i+1) (t+1) ≤ u) (hi : u ≤ start (i+1) (t+2))
    (kl : start i (t+2) ≤ k) (kh : k ≤ start i (t+3)) :
    distance (i+1) (u+k) = 2 * distance (i+1) u + distance i k := by
  have old := onLine lo hi
  have rest := onLine kl kh
  have all := onLine (i := i+1) (t := t+2) (n := u+k)
    (by rw [start]; exact Nat.add_le_add lo kl) (by rw [start]; exact Nat.add_le_add hi kh)
  unfold OnLine at old rest all
  rw [base, start, Nat.mul_add, Nat.mul_add] at all
  rw [double (t+1) u, double (t+1) (start (i+1) (t+1))] at all
  simp only [show t + 1 + 1 = t + 2 from rfl] at all
  omega

private theorem three_price (u : Nat) : distance 0 (u+1) = 2 * distance 0 u + 1 := by
  have h : ∀ q, distance 0 q = 2^q-1 := fun q => by
    rw [frameStewart_distance]
    exact frameStewart_recurrence.1 _
  have := Nat.two_pow_pos u
  rw [h,h,Nat.pow_succ]
  omega

/-- Put u fixed smaller disks on Y, lifting the remaining board by
the inclusion of the unoccupied pegs. -/
private def stack (u : Nat) (Y : Fin (i+4)) (b : Board k (i+3)) : Board (u+k) (i+4) :=
  joinRanks (fun _ => Y) (liftPeg Y ∘ b)

private theorem top (Y : Fin (i+4)) (b : Board k (i+3)) (d : Fin (u+k)) (small : d.val < u) :
    stack u Y b d = Y := by simp [stack, joinRanks, small]

private theorem below (u : Nat) (Y : Fin (i+4)) (b : Board k (i+3)) (d : Fin k) :
    stack u Y b (Fin.natAdd u d) = liftPeg Y (b d) := by
  simp [stack, joinRanks, Nat.not_lt.mpr (Nat.le_add_right u d.val)]

private theorem high_rank {d : Fin (u+k)} (ge : ¬ d.val < u) :
    ∃ a : Fin k, d = Fin.natAdd u a := by
  refine ⟨⟨d.val-u,by omega⟩,Fin.ext ?_⟩
  change d.val = u + (d.val-u)
  omega

private theorem move_under (u : Nat) (Y : Fin (i+4)) (b : Board k (i+3))
    (d : Fin k) (Z : Fin (i+3)) (leg : Legal b (d,Z)) :
    Legal (stack u Y b) (Fin.natAdd u d, liftPeg Y Z) ∧
    place (stack u Y b) (Fin.natAdd u d) (liftPeg Y Z) = stack u Y (place b d Z) := by
  constructor
  · change stack u Y b (Fin.natAdd u d) ≠ liftPeg Y Z ∧
      ∀ e, e < Fin.natAdd u d → stack u Y b e ≠ stack u Y b (Fin.natAdd u d) ∧
        stack u Y b e ≠ liftPeg Y Z
    rw [below]
    refine ⟨fun eq => leg.1 (lift_inj Y eq), ?_⟩
    intro e lt
    by_cases small : e.val < u
    · rw [top Y b e small]
      exact ⟨(lift_off _ _).symm, (lift_off _ _).symm⟩
    obtain ⟨a,rfl⟩ := high_rank small
    rw [below]
    change u + a.val < u + d.val at lt
    have old := leg.2 a (by change a.val < d.val; omega)
    exact ⟨fun eq => old.1 (lift_inj Y eq), fun eq => old.2 (lift_inj Y eq)⟩
  · funext e
    by_cases small : e.val < u
    · have ne : e ≠ Fin.natAdd u d := by
        intro eq
        rw [eq] at small
        change u + d.val < u at small
        omega
      simp only [place, ne, ite_false, top _ _ _ small]
    obtain ⟨a,rfl⟩ := high_rank small
    by_cases eq : a = d
    · subst a
      simp [place, below]
    have ne : Fin.natAdd u a ≠ Fin.natAdd u d := fun h =>
      eq (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    simp [place, below, ne, eq]

private theorem under {b c : Board k (i+3)} {f : Nat} (u : Nat) (Y : Fin (i+4))
    (r : Reach b c f) : Reach (stack u Y b) (stack u Y c) f := by
  obtain ⟨ys,leg,rfl,count⟩ := r
  suffices reach : Reach (stack u Y b) (stack u Y (run b ys)) ys.length from reach.weaken count
  clear count
  induction ys generalizing b with
  | nil => exact Reach.refl _
  | cons a ys ih =>
    obtain ⟨d,Z⟩ := a
    obtain ⟨step,update⟩ := move_under u Y b d Z leg.1
    obtain ⟨zs,legal,finish,len⟩ := ih leg.2
    refine ⟨(Fin.natAdd u d, liftPeg Y Z) :: zs, ⟨step,?_⟩, ?_, by simpa using len⟩
    · rw [update]
      exact legal
    · rw [run,run]
      rw [update]
      exact finish

private theorem park (P Y : Fin (i+3)) (u k : Nat) :
    Reach (n := u+k) (fun _ => P)
      (joinRanks (j := u) (k := k) (fun _ => Y) (fun _ => P)) (distance i u) := by
  have path := ((distance_spec i u).1 P Y).above_fixed (k := k) (fun _ => P)
  have uniform : joinRanks (j := u) (k := k) (fun _ => P) (fun _ => P) = fun _ => P := by
    funext d
    simp [joinRanks]
  rw [uniform] at path
  exact path

private theorem firstCode {Y : Fin 3} {b : Board (u+1) 3}
    (lo : t+1 ≤ u) (hi : u ≤ t+2) (atY : ∀ d, d.val < u → b d = Y) :
    ∃ cs, Ordered cs (u+1) t b ∧ code cs = [(Y,u)] := by
  obtain ⟨cs,ord⟩ := Columns.three (t := t) (final := b) (Y := Y)
    (by rw [start]; omega) (by rw [start]; omega) (fun d hd => atY d (by omega))
  have len := congrArg List.length ord.indices
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (by simpa using len : cs.length = 1)
  have sz := congrArg List.length (Endpoints.ranks ord)
  simp only [List.length_map, List.length_range, listed, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, Nat.add_sub_cancel] at sz
  obtain ⟨hit,_,same,_⟩ := ord.columns a List.mem_cons_self
  have rank := (ord.ranks a.bottom).mp (List.mem_flatMap.mpr ⟨_,List.mem_cons_self,hit⟩)
  have peg := (same _ hit).symm.trans (atY _ (by omega))
  exact ⟨[a],ord,by simp [code, peg, sz]⟩

private theorem liftedCode {cs : List (Column k (i+3))}
    (h : Admissible (i+1) n t A B ((Y,u)::ps)) (eq : code cs = ps.map (dropPeg Y)) :
    code (cs.map (Columns.shift u (liftPeg Y))) = ps := by
  let f : Fin (i+3) × Nat → Fin (i+4) × Nat := fun a => (liftPeg Y a.1, a.2)
  have changeLabel : code (cs.map (Columns.shift u (liftPeg Y))) = (code cs).map f := by
    simp [code, Columns.shift, Columns.recode, f, Function.comp_def]
  rw [changeLabel, eq, List.map_map]
  apply Eq.trans _ (List.map_id (l := ps))
  apply List.map_congr_left
  intro a ha
  simp [f,dropPeg,lift_omit _ _ (away h _ ha)]

/-- Reach the prescribed board from a full tower with the exact half
budget. The largest disk is still on the source. -/
theorem assemble (h : Admissible i n t P X parts) :
    ∃ (b : Board n (i+3)) (cs : List (Column n (i+3))) (f : Nat), Ordered cs n t b ∧ code cs = parts ∧
      (∀ d : Fin n, d.val+1 = n → b d = P) ∧
      Reach (fun _ => P) b f ∧ distance i n = 2*f+1 := by
  induction i generalizing n with
  | zero =>
    obtain ⟨u,Y,rfl,rfl,lo,hi⟩ := single h
    let b : Board (u+1) 3 := joinRanks (j := u) (k := 1) (fun _ => Y) (fun _ => P)
    have home : ∀ d : Fin (u+1), d.val < u → b d = Y :=
      fun d hd => by simp [b,joinRanks,hd]
    obtain ⟨cs,ord,eq⟩ := firstCode lo hi home
    refine ⟨b,cs,_,ord,eq,?_,park P Y u 1,three_price _⟩
    intro d hd
    simp [b,joinRanks,show ¬ d.val < u by omega]
  | succ i ih =>
    obtain ⟨u,k,Y,ps,rfl,rfl,lo,hi,rest⟩ := peel h
    obtain ⟨b,cs,f,ord,eq,src,path,cost⟩ := ih rest
    have more : 0 < k := by have := rest.total; omega
    have yp : Y ≠ P := (h.safe _ List.mem_cons_self).1
    have first := park P Y u k
    have next := under u Y path
    have both : stack u Y (fun _ : Fin k => omitPeg Y P) =
        joinRanks (j := u) (k := k) (fun _ => Y) (fun _ => P) := by
      simp only [stack, Function.comp_def, lift_omit _ _ yp.symm]
    rw [both] at next
    have order := Columns.prepend (q := i+3) (u := u) (Y := Y) (final := stack u Y b)
      ord (by omega) more lo hi (top Y b) (liftPeg Y) (fun d _ => below u Y b d)
    refine ⟨stack u Y b,_,_,order,?_,?_,first.trans next,?_⟩
    · have e := liftedCode h eq
      simp only [code, List.map_cons] at e ⊢
      rw [e]
      simp [Columns.first]
    · intro d hd
      obtain ⟨a,rfl⟩ := high_rank (d := d) (u := u) (by omega)
      change u + a.val + 1 = u + k at hd
      rw [below,src _ (by omega),lift_omit _ _ yp.symm]
    · rw [split_price lo hi rest.cell.1 rest.cell.2,cost]
      omega

/-- The promised upper bound forces both minimality and the first
visit property of the final move. -/
private theorem metric_of_budget {f : Nat} (last : m.val+1 = n)
    (legal : LegalPath (fun _ => P) (xs ++ [(m,X)]))
    (len : xs.length ≤ f) (cost : distance i n = 2*f+1) : MetricHalf i P X m xs := by
  have all := pivotLower (i := i) last legal
    ⟨(m,X),List.mem_append_right _ List.mem_cons_self,rfl⟩ P (.inl rfl)
  simp only [List.length_append, List.length_nil, List.length_cons] at all
  refine ⟨last,?_,legal,by omega⟩
  intro early
  have lower := pivotLower (i := i) last ((legalPath_append ..).mp legal).1 early P (.inl rfl)
  omega

/-- A minimum half path whose terminal code is exactly the input. -/
theorem half (h : Admissible i n t P X parts) (last : m.val+1 = n) :
    ∃ left cs, MetricHalf i P X m left ∧ Ordered cs n t (run (fun _ => P) left) ∧
      code cs = parts := by
  obtain ⟨b,cs,f,ord,eq,src,⟨left,valid,runEq,len⟩,cost⟩ := assemble h
  have final : Legal b (m,X) := by
    refine ⟨fun e => h.ne ((src m last).symm.trans e),?_⟩
    intro d lt
    obtain ⟨a,ha,hd⟩ := List.mem_flatMap.mp ((ord.ranks d).mpr (by omega))
    have off := h.safe (a.peg,a.disks.length) (by rw [← eq]; exact List.mem_map_of_mem ha)
    change b d ≠ b m ∧ b d ≠ X
    rw [(ord.columns a ha).2.2.1 d hd,src m last]
    exact off
  refine ⟨left,cs,metric_of_budget last ?_ len cost,by rw [runEq]; exact ord,eq⟩
  rw [legalPath_append,runEq]
  exact ⟨valid,final,True.intro⟩

private def exchange (P X Z : Fin p) : Fin p :=
  if Z = P then X else if Z = X then P else Z

private theorem twice (P X Z : Fin p) : exchange P X (exchange P X Z) = Z := by
  by_cases zp : Z = P
  · simp [exchange, zp]
  by_cases zx : Z = X
  · simp [exchange, zx, show X ≠ P by omega]
  simp [exchange, zp, zx]

/-- Every metric half extends to a minimum transfer. Reverse it while
exchanging the source and target peg labels. -/
theorem extend (h : MetricHalf i P X m xs) :
    ∃ ys, LegalPath (fun _ => P) (xs ++ (m,X) :: ys) ∧
      run (fun _ => P) (xs ++ (m,X) :: ys) = (fun _ => X) ∧
      (xs ++ (m,X) :: ys).length = frameStewart (i+3) n := by
  let b := run (fun _ => P) xs
  have inj (U V : Fin (i+3)) (e : exchange P X U = exchange P X V) : U = V :=
    (twice P X U).symm.trans ((congrArg (exchange P X) e).trans (twice P X V))
  have valid := (legalPath_append ..).mp h.legal
  have same : exchange P X ∘ b = place b m X := by
    funext d
    by_cases eq : d = m
    · subst d
      simp [b,h.source,exchange,place]
    have last := h.last
    have safe := valid.2.1.2 d (by change d < m; omega)
    change b d ≠ b m ∧ b d ≠ X at safe
    have first : b m = P := h.source
    rw [first] at safe
    simp [exchange,place,eq,safe.1,safe.2]
  obtain ⟨zs,legal,finish,count⟩ := path_backwards _ _ valid.1
  obtain ⟨ys,good,final,size⟩ := rename_pegs _ inj b zs legal
  rw [finish,same] at final
  rw [same] at good
  refine ⟨ys,?_,?_,?_⟩
  · rw [legalPath_append]
    exact ⟨valid.1,valid.2.1,good⟩
  · rw [run_append,run]
    exact final.trans (by funext d; simp [exchange])
  · rw [List.length_append, List.length_cons, size,count,h.value]
    omega

/-- Every admissible list in level three and above occurs with its
prescribed labels and complete fibres on a minimum full transfer. -/
theorem realized (h : Admissible i n t P X parts) (level : 1 ≤ t) (last : m.val+1 = n) :
    ∃ left right cs, MetricHalf i P X m left ∧
      Ordered cs n t (run (fun _ => P) left) ∧ Exact cs P X (run (fun _ => P) left) ∧
      code cs = parts ∧ LegalPath (fun _ => P) (left ++ (m,X) :: right) ∧
      run (fun _ => P) (left ++ (m,X) :: right) = (fun _ => X) ∧
      (left ++ (m,X) :: right).length = frameStewart (i+3) n := by
  obtain ⟨left,cs,metric,ord,eq⟩ := half h last
  obtain ⟨right,path⟩ := extend metric
  have ex := exactColumns metric h.cell.1 h.cell.2 (by omega) ord
  exact ⟨left,right,cs,metric,ord,ex,eq,path⟩

end Hanoi.Replay.Converse
