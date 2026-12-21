module

public import Early
public import Locks

@[expose] public section

/-!
# An explicit bound on moves made before the first tower settles

An omitted-peg block cannot contain a complete interval. It cannot
contain the initial star either. Hence the first complete half of level
h with 2^(h-2) at least the block allowance cannot fit into the early
prefix. The result is uniform in the chosen midpoint and path.
-/

namespace Hanoi.Replay.Advance
open Essential Propagation FirstSplit Metric Shuffle Early Coverage

set_option autoImplicit false

variable {n p i t u r h k : Nat}

section Labels

variable {W V : Word p} {Y : Fin p} {bs : List (Word p)} {l m j : Nat}

private def label (bs : List (Word p)) (j : Nat) : Nat :=
  match bs with
  | [] => 0
  | b::bs => if j < b.length then 0 else label bs (j-b.length)+1

private theorem monotone (bs : List (Word p)) (le : l ≤ m) :
    label bs l ≤ label bs m := by
  induction bs generalizing l m with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [label,label]
    split
    · exact Nat.zero_le _
    split
    · omega
    exact Nat.succ_le_succ (ih (by omega))

private theorem locate (lt : j < bs.flatten.length) :
    ∃ b : Word p, bs[label bs j]? = some b ∧
      ∀ e, Coverage.read bs.flatten j e → e ∈ b := by
  induction bs generalizing j with
  | nil => simp at lt
  | cons b bs ih =>
    rw [List.flatten_cons,List.length_append] at lt
    by_cases here : j < b.length
    · refine ⟨b,by rw [label,ite_eq_left here]; rfl,?_⟩
      intro e he
      rw [Coverage.read,List.flatten_cons,List.getElem?_append_left here] at he
      exact List.mem_of_getElem? he
    obtain ⟨z,hit,contains⟩ := ih (j := j-b.length) (by omega)
    refine ⟨z,by rw [label,ite_eq_right here,List.getElem?_cons_succ,hit],?_⟩
    intro e he
    rw [Coverage.read,List.flatten_cons,List.getElem?_append_right (by omega : b.length ≤ j)]
      at he
    exact contains e he

private def idx (bs : List (Word p)) (j : Nat) : Nat :=
  label bs (min j (bs.flatten.length - 1))

private theorem idx_mono (bs : List (Word p)) (le : l ≤ m) : idx bs l ≤ idx bs m :=
  monotone bs (by omega)

private theorem block (pos : 0 < bs.flatten.length) (j : Nat) :
    ∃ b : Word p, bs[idx bs j]? = some b :=
  let ⟨b,get,_⟩ := locate (bs := bs)
    (j := min j (bs.flatten.length - 1)) (by omega)
  ⟨b,get⟩

private theorem crossing (pos : 0 < bs.flatten.length) (sub : W <+: bs.flatten)
    (pieces : ∀ b ∈ bs, b ≠ [] ∧ ∃ Z, Z ≠ Y ∧ Avoids Z b)
    (useAll : ∀ Z, Z ≠ Y → ∃ X, Saw (Coverage.read W) l m Z X) : idx bs l < idx bs m := by
  obtain ⟨b,get⟩ := block pos l
  obtain ⟨_,Z,zy,off⟩ := pieces _ (List.mem_of_getElem? get)
  obtain ⟨X,j,lo,hi,hit⟩ := useAll Z zy
  have here : Coverage.read bs.flatten j (edge Z X) := by
    obtain ⟨R,eq⟩ := sub
    have small : j < W.length := (List.getElem?_eq_some_iff.mp hit).choose
    rw [Coverage.read,← eq,List.getElem?_append_left small]
    exact hit
  have inRange : j < bs.flatten.length := (List.getElem?_eq_some_iff.mp here).choose
  obtain ⟨b',get',seen⟩ := locate inRange
  have begin := idx_mono bs lo
  have stop := idx_mono bs hi
  apply Nat.lt_of_not_ge
  intro bad
  have eq : label bs j = idx bs l := by
    have : label bs j = idx bs j := by unfold idx; rw [Nat.min_eq_left (by omega)]
    omega
  rw [eq,get] at get'
  have same := Option.some.inj get'
  subst b'
  have edgeHit : Avoids Z [edge Z X] := by
    intro e he
    exact off e ((List.mem_singleton.mp he).symm ▸ seen _ here)
  exact edgeHit.step.1.1 rfl

/-- Complete intervals must each cross a new block boundary, including
when two consecutive intervals share their endpoint move. -/
theorem block_bound (hp : 3 ≤ p) (pos : 0 < W.length) (sub : W <+: V)
    (split : Sparse Y t V) {P : Fin p}
    (pattern : Pattern (Coverage.read W) (Others Y) P k l m) : k+2 ≤ t := by
  obtain ⟨bs,rfl,len,pieces⟩ := split
  have nz := Nat.lt_of_lt_of_le pos sub.length_le
  obtain ⟨a,_,first,chain⟩ := pattern
  have lead : idx bs l < idx bs a := by
    apply crossing nz sub pieces
    intro Z zy
    by_cases eq : P = Z
    · subst Z
      obtain ⟨X,xy,xp⟩ := spare_peg hp Y P
      exact ⟨X,first X xy xp.symm⟩
    exact ⟨P,(first Z zy eq).symm⟩
  have gain : idx bs a + k ≤ idx bs m := by
    clear first lead
    induction chain with
    | nil => omega
    | @step _ a b _ _ full _ ih =>
      have step : idx bs a < idx bs b := by
        apply crossing nz sub pieces
        intro Z zy
        obtain ⟨X,xy,xz⟩ := spare_peg hp Y Z
        exact ⟨X,full Z X zy xy xz.symm⟩
      omega
  obtain ⟨b,get⟩ := block nz m
  have fin : idx bs m < bs.length := (List.getElem?_eq_some_iff.mp get).choose
  omega

end Labels

section Pattern

variable {P X : Fin (i+3)} {m : Fin n} {xs : List (Move n (i+3))}

private theorem first_group
    (h : MetricHalf i P X m xs) (level : 2 ≤ t)
    (lo : start i (t+1) ≤ n) (hi : n ≤ start i (t+2)) :
    ∃ d Y pre tail, xs = pre ++ (d,Y) :: tail ∧ (∀ z ∈ pre, z.1 < d) ∧
      distance i (d.val+1) = 2*pre.length+1 ∧
      start i t ≤ d.val+1 ∧ d.val+1 ≤ start i (t+1) := by
  have room := Global.enough (by omega) lo
  have lower := Halves.tight h room
  cases i with
  | zero =>
    obtain ⟨d,Y,pre,tail,cut⟩ := Base.threeCut lower (by omega)
    have size := cut.rank
    rw [start] at lo hi
    exact ⟨d,Y,pre,tail,cut.eq,cut.early,cut.price,by rw [start,start]; omega⟩
  | succ i =>
    obtain ⟨d,Y,pre,tail,cut⟩ := lower.firstCut (by have := h.last; omega)
    obtain ⟨low,up,_⟩ := cut.cells lo hi
    exact ⟨d,Y,pre,tail,cut.eq,cut.early,cut.price,low,up⟩

private theorem child
    (h : MetricHalf i P X m xs) (level : 2 ≤ t)
    (lo : start i (t+1) ≤ n) (hi : n ≤ start i (t+2)) :
    ∃ (u : Nat) (j : Fin u) (Y : Fin (i+3)) (ys : List (Move u (i+3))),
      MetricHalf i P Y j ys ∧ start i t ≤ u ∧ u ≤ start i (t+1) ∧
      word (fun _ => P) (ys ++ [(j,Y)]) <+: word (fun _ => P) (xs ++ [(m,X)]) := by
  obtain ⟨d,Y,pre,tail,eq,early,cost,low,up⟩ := first_group h level lo hi
  have both : xs ++ [(m,X)] = (pre ++ [(d,Y)]) ++ (tail ++ [(m,X)]) := by
    rw [eq]
    simp [List.append_assoc]
  have leg := h.legal
  rw [both,legalPath_append] at leg
  obtain ⟨legal,_,letters,_⟩ := Metric.project (u := d.val+1) d.isLt
    (b := fun _ => P) (fun _ => rfl) leg.1
  have head : outer (d.val+1) pre = pre := List.filter_eq_self.mpr
    (fun z hz => decide_eq_true (by have := early z hz; omega))
  have all : outer (d.val+1) (pre ++ [(d,Y)]) = pre ++ [(d,Y)] := by
    simpa [outer] using head
  have split : trim (d.val+1) (pre ++ [(d,Y)]) =
      trim (d.val+1) pre ++ [(Fin.last d.val,Y)] := by
    rw [trim_append,trim_keep (a := (d,Y)) (Nat.lt_succ_self _)]
    rfl
  rw [split] at legal letters
  refine ⟨_,Fin.last d.val,Y,trim (d.val+1) pre,⟨rfl,?_,legal,?_⟩,low,up,?_⟩
  · rw [trim_visits d.isLt]
    rintro ⟨z,hz,zEq⟩
    exact Fin.ne_of_lt (early z hz) zEq
  · rw [trim_length,head]
    exact cost
  · rw [letters,all,both,word_append (fun _ => P) (pre ++ [(d,Y)])]
    exact List.prefix_append _ _

/-- Every half path contains an initial half at every lower level.
The displayed budget includes that smaller half's pivot move. -/
theorem initial (metric : MetricHalf i P X m xs)
    (small : 2 ≤ h) (level : h ≤ t)
    (lo : start i t ≤ n) (hi : n ≤ start i (t+1)) :
    ∃ W : Word (i+3), W <+: word (fun _ => P) (xs ++ [(m,X)]) ∧
      0 < W.length ∧ 2 * W.length ≤ distance i (start i (h+1)) + 1 ∧
      Pattern (Coverage.read W) (fun _ => True) P (2^(h-2)-1) 0 W.length := by
  induction level generalizing n m X xs with
  | refl =>
    have shape := (Global.levels small i metric lo hi).1
    refine ⟨_,List.prefix_refl _,?_,?_,shape⟩
    · simp
    · have lower := support i h (start i (h+1))
      have eq := onLine lo hi
      unfold OnLine at eq
      have := Nat.mul_le_mul_left (2^h) hi
      have cost := metric.cost
      simp only [length_word,List.length_append,List.length_nil,List.length_cons]
      omega
  | @step s hs ih =>
    change h ≤ s at hs
    obtain ⟨v,d,Y,ys,metric',a,b,sub⟩ := child metric (by omega) lo hi
    obtain ⟨W,pre,pos,bound,pat⟩ := ih metric' a b
    exact ⟨W,pre.trans sub,pos,bound,pat⟩

end Pattern

private theorem compare {U V W : Word p} (u : U <+: W) (v : V <+: W)
    (le : U.length ≤ V.length) : U <+: V := by
  rw [List.prefix_iff_eq_take] at u v ⊢
  rw [v,List.take_take,Nat.min_eq_left le]
  exact u

section High

variable {P X Y : Fin (i+4)} {Z : Fin (i+3)} {m : Fin n}
  {xs : List (Move n (i+4))} {ys : List (Move k (i+3))} {j : Fin k}

/-- A sparse prefix ends strictly before the last move of the initial
half of level h. The use of the reduced alphabet is explicit. -/
theorem limit {V : Word (i+4)}
    (metric : MetricHalf i (omitPeg Y P) Z j ys) (off : P ≠ Y)
    (lo : start i t ≤ k) (hi : k ≤ start i (t+1))
    (small : 2 ≤ h) (level : h ≤ t) (enough : r ≤ 2^(h-2))
    (sparse : Sparse Y r V)
    (sub : V <+: (word (fun _ => omitPeg Y P) (ys ++ [(j,Z)])).map
      (renameEdge (liftPeg Y))) :
    2*V.length+1 ≤ distance i (start i (h+1)) := by
  obtain ⟨W,pre,pos,len,pat⟩ := initial metric small level lo hi
  have full := Lift.patternMap off pat
  by_cases le : W.length ≤ V.length
  · have inside := compare (pre.map (renameEdge (liftPeg Y))) sub (by simpa using le)
    have bound := block_bound (by omega) (by simpa using pos) inside sparse full
    omega
  omega

private theorem no_visits (source : P ≠ Y)
    (safe : ∀ z ∈ xs, u ≤ z.1.val → z.2 ≠ Y) : Avoids Y (high u (fun _ => P) xs) := by
  apply avoid_high
  intro d hd visit
  have stay {c : Board n (i+4)} (on : c d ≠ Y) {zs : List (Move n (i+4))}
      (off : ∀ z ∈ zs, u ≤ z.1.val → z.2 ≠ Y) : ¬ AtPeg c zs d Y := by
    induction zs generalizing c with
    | nil => simp [AtPeg,run,on]
    | cons z zs ih =>
      intro hit
      rcases atPeg_cons.mp hit with early | later
      · exact on early
      · apply ih _ (fun w hw => off w (List.mem_cons_of_mem _ hw)) later
        by_cases eq : d = z.1
        · simpa [place,eq] using off z List.mem_cons_self (eq ▸ hd)
        simp [place,eq,on]
  exact stay source safe visit

private theorem highHalf {m : Fin (u+k)} {xs : List (Move (u+k) (i+4))}
    (metric : MetricHalf (i+1) P X m xs)
    (source : P ≠ Y) (target : X ≠ Y)
    (positive : 0 < k) (fee : (trim u xs).length = distance (i+1) u)
    (safe : ∀ z ∈ xs, u ≤ z.1.val → z.2 ≠ Y) :
    ∃ j ys, MetricHalf i (omitPeg Y P) (omitPeg Y X) (n := k) j ys ∧
      distance (i+1) (u+k) = 2 * distance (i+1) u + distance i k ∧
      (word (fun _ => omitPeg Y P) ys).map (renameEdge (liftPeg Y)) =
        high u (fun _ => P) xs := by
  obtain ⟨valid,step,_⟩ := (legalPath_append ..).mp metric.legal
  have last := metric.last
  let j : Fin k := ⟨k-1,by omega⟩
  have size : j.val+1 = k := by simp only [j]; omega
  have rank : Fin.natAdd u j = m := Fin.ext (by change u+j.val = m.val; omega)
  obtain ⟨ys,legal,board,moves,letters⟩ := projectMoves
    (b := fun _ => omitPeg Y P) (fun _ => (lift_omit _ _ source).symm)
    valid (no_visits source safe)
  have idle : ¬ Visits ys j := by
    rintro ⟨z,hz,eq⟩
    have hit : liftMove u Y z ∈ xs.filter (fun a => decide (u ≤ a.1.val)) := by
      rw [← moves]
      exact List.mem_map_of_mem hz
    exact metric.idle ⟨_,(List.mem_filter.mp hit).1, by change Fin.natAdd u z.1 = m; rw [eq,rank]⟩
  have final : LegalPath (fun _ => omitPeg Y P) (ys ++ [(j,omitPeg Y X)]) := by
    rw [legalPath_append]
    refine ⟨legal,⟨?_,?_⟩,trivial⟩
    · intro e
      apply step.1
      change run (fun _ => P) xs m = X
      rw [← rank,board,e,lift_omit _ _ target]
    intro d lt
    have smaller : Fin.natAdd u d < m := by
      rw [← rank]
      change u+d.val < u+j.val
      change d < j at lt
      omega
    have clear := step.2 _ smaller
    change run (fun _ => P) xs (Fin.natAdd u d) ≠ run (fun _ => P) xs m ∧
      run (fun _ => P) xs (Fin.natAdd u d) ≠ X at clear
    rw [← rank,board,board] at clear
    exact ⟨fun e => clear.1 (congrArg (liftPeg Y) e), fun e =>
      clear.2 ((congrArg (liftPeg Y) e).trans (lift_omit _ _ target))⟩
  have lower := pivotLower (i := i) size final
    ⟨_,List.mem_append_right _ List.mem_cons_self,rfl⟩ (omitPeg Y P) (.inl rfl)
  simp only [List.length_append,List.length_nil,List.length_cons] at lower
  have upper := frameStewart_recurrence.2.2.1 i u k positive
  have cap : distance (i+1) (u+k) ≤ 2 * distance (i+1) u + distance i k := by
    rw [frameStewart_distance,frameStewart_distance,frameStewart_distance]
    exact upper
  have price := metric.cost
  have sum := length_split u (fun _ => P) xs
  rw [← letters,List.length_map,length_word,fee] at sum
  exact ⟨j,ys,⟨size,idle,final,by omega⟩,by omega,letters⟩

private theorem prefix_bound {V : Word (i+4)}
    (metric : MetricHalf (i+1) P X m xs)
    (source : P ≠ Y) (target : X ≠ Y)
    (small : u < n) (fee : (trim u xs).length = distance (i+1) u)
    (safe : ∀ z ∈ xs, u ≤ z.1.val → z.2 ≠ Y)
    (level : 3 ≤ t) (lo : start (i+1) t ≤ n) (hi : n ≤ start (i+1) (t+1))
    (sub : V <+: high u (fun _ => P) xs) (sparse : Sparse Y r V)
    (base : 2 ≤ h) (lt : h ≤ t) (enough : r ≤ 2^(h-2)) :
    2*V.length+1 ≤ distance i (start i (h+1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt small)
  obtain ⟨a,ys,valid,split,letters⟩ := highHalf metric source target (by omega) fee safe
  have child := (onLineSplit (i := i) (t := t-1) (r := u) (n := u+k)
    (by rw [show t-1+1 = t by omega]; exact onLine lo hi) (Nat.le_of_lt small)
    (by rw [Nat.add_sub_cancel_left]; exact split)).2
  rw [show t-1+1 = t by omega,Nat.add_sub_cancel_left] at child
  rw [← letters] at sub
  apply limit valid source child.lo child.hi base lt enough sparse
  rw [word_append,List.map_append]
  exact sub.trans (List.prefix_append _ _)

open Budget Arranged Endpoints

/-- Physical early-action bound. Any choice h with 2^(h-2) at least
the omission budget (at most t-1) suffices. In particular the first such h is
logarithmic in t. The distance on the right uses one fewer peg. -/
theorem upper (level : 3 ≤ t) (lo : start (i+1) t ≤ n) (hi : n ≤ start (i+1) (t+1))
    (metric : MetricHalf (i+1) P X m xs) :
    ∃ a cs A B, Ordered (a::cs) n (t-2) (run (fun _ => P) xs) ∧
      Exact (a::cs) P X (run (fun _ => P) xs) ∧
      xs = A ++ B ∧ Ends a.disks.length A ∧ (∀ z ∈ B, a.disks.length ≤ z.1.val) ∧
      (∀ d : Fin n, d.val < a.disks.length → run (fun _ => P) A d = a.peg) ∧
      ∀ h, 2 ≤ h → h ≤ t → allowance (i+1) (t-1) a.disks.length ≤ 2^(h-2) →
        2*(high a.disks.length (fun _ => P) A).length+1 ≤ distance i (start i (h+1)) := by
  obtain ⟨a,cs,A,B,ord,ex,eq,stop,quiet,home,_,blocks⟩ := necessary level lo hi metric
  obtain ⟨ds,o,e,time⟩ := Timing.half level lo hi metric
  have same := Converse.uniqueColumns o e ord ex (.inr rfl)
  subst ds
  refine ⟨a,cs,A,B,ord,ex,eq,stop,quiet,home,?_⟩
  intro h base lt enough
  have rank := Locks.bottom ord ex [] a cs rfl
  simp [listed] at rank
  have indices : (a::cs).map Column.index = (List.range ((i+1)+1)).reverse := ord.indices
  rw [List.range_succ,List.reverse_append,List.reverse_singleton] at indices
  have idx : a.index = i+1 := (List.cons.inj indices).1
  have bound := (ord.ranks a.bottom).mp
    (List.mem_flatMap.mpr ⟨a,List.mem_cons_self,(ord.columns a List.mem_cons_self).1⟩)
  have limitRank : a.disks.length < n := by omega
  have hit := time.groups a List.mem_cons_self
  have pair := (ex.pegs a.peg).mp (List.mem_map_of_mem List.mem_cons_self)
  have price : (trim a.disks.length xs).length = distance (i+1) a.disks.length := by
    have mem (d : Fin n) : d ∈ a.disks ↔ d.val < a.disks.length := by
      simpa [listed] using ex.interval [] a cs rfl d
    have equal : outer a.disks.length xs = track a xs := by
      apply List.filter_congr
      intro z _
      simp only [mem]
    rw [trim_length,equal]
    have cost := hit.price
    rw [idx] at cost
    exact cost
  refine prefix_bound metric pair.1.symm pair.2.symm limitRank price
    (fun z hz ge => hit.off _ hz (by omega)) level lo hi ?_ blocks base lt enough
  · rw [eq,high_append]
    exact List.prefix_append _ _

end High

/-- On five pegs throughout level seven the inner prefix has at most
160 moves. This is a uniform upper bound, with no assertion of sharpness. -/
theorem five {P X : Fin 5} {m : Fin n} {xs : List (Move n 5)}
    (lo : 84 ≤ n) (hi : n ≤ 120) (metric : MetricHalf 2 P X m xs) :
    ∃ a cs A B, Arranged.Ordered (a::cs) n 5 (run (fun _ => P) xs) ∧
      Endpoints.Exact (a::cs) P X (run (fun _ => P) xs) ∧
      xs = A ++ B ∧ Ends a.disks.length A ∧ (∀ z ∈ B, a.disks.length ≤ z.1.val) ∧
      (∀ d : Fin n, d.val < a.disks.length → run (fun _ => P) A d = a.peg) ∧
      (high a.disks.length (fun _ => P) A).length ≤ 160 := by
  obtain ⟨a,cs,A,B,o,e,eq,stop,quiet,home,bound⟩ := upper (i := 1) (t := 7)
    (by decide) (by simpa [start] using lo) (by simpa [start] using hi) metric
  have size := bound 5 (by decide) (by decide) (by unfold allowance; split <;> decide)
  have value := onLine (i := 1) (t := 6) (n := start 1 6) (Nat.le_refl _) (by simp [start])
  unfold OnLine at value
  have rate : distance 1 (start 1 (5+1)) = 321 := by
    change distance 1 (start 1 6) = 321
    have : base 1 6 = 321 := by simp [base]
    omega
  rw [rate] at size
  exact ⟨a,cs,A,B,o,e,eq,stop,quiet,home,by omega⟩

end Hanoi.Replay.Advance
