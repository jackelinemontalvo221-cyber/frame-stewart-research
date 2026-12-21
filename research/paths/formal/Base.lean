module

public import FirstSplit
public import Metric
public import Columns
public import Bridge

@[expose] public section

/-!
# Three-peg base of the structure induction

The prefix of a tight half up to the penultimate disk's first move
is metric. Its remaining suffix supplies the sharp active witness.
For a metric half the smaller transfer splits into two opposite
metric halves. Reversing the second pattern covers the terminal star.
-/

namespace Hanoi.Replay.Base
open Essential Propagation FirstSplit Metric Coverage Bridge

set_option autoImplicit false

variable {n t : Nat} {P X Y : Fin 3} {m : Fin n} {xs : List (Move n 3)}

private theorem threeValue (n : Nat) : distance 0 n = 2^n-1 := by
  rw [frameStewart_distance]
  exact frameStewart_recurrence.1 _

private theorem source (h : Half 0 P X m xs) :
    run (fun _ => P) xs m = P :=
  run_stationary _ _ _ (fun a ha eq => h.idle ⟨a,ha,eq⟩)

private theorem distinct (h : Half 0 P X m xs) : P ≠ X :=
  fun e => ((legalPath_append ..).mp h.legal).2.1.1 ((source h).trans e)

private theorem home (h : Half 0 P X m xs) (large : 2 ≤ n) :
    ∃ Y : Fin 3, P ≠ Y ∧ X ≠ Y ∧
      ∀ j : Fin n, j.val+1 < n → run (fun _ => P) xs j = Y := by
  have last := h.last
  let i : Fin n := ⟨0, by omega⟩
  have ci := h.clear i (by simp only [i, Fin.lt_def]; omega)
  refine ⟨_, ci.1.symm, ci.2.symm, ?_⟩
  intro j hj
  have cj := h.clear j (by omega)
  have px := distinct h
  omega

/-- The one auxiliary column uses all ranks except the last. -/
theorem ordered (h : MetricHalf 0 P X m xs)
    (lo : start 0 (t+2) ≤ n) (hi : n ≤ start 0 (t+3)) :
    ∃ cs, Arranged.Ordered cs n t (run (fun _ => P) xs) := by
  have large : 2 ≤ n := by rw [start] at lo; omega
  obtain ⟨Y, _, _, all⟩ := home (ofShortest h.last h.idle h.legal large h.value) large
  exact Columns.three lo hi all

theorem price (u : Nat) :
    distance 0 (u+1) = 2*distance 0 u + 1 := by
  have := Nat.two_pow_pos u
  rw [threeValue, threeValue, Nat.pow_succ]
  omega

/-- The moves before the pivot, unchanged as an edge word, are the
smaller optimal transfer on the two non-final endpoints. -/
private theorem splitThree {u : Nat} (h : MetricHalf 0 P X m xs) (nu : n = (u+1)+1) :
    ∃ (Y : Fin 3) (l r : List (Move (u+1) 3)),
      P ≠ Y ∧ X ≠ Y ∧
      MetricHalf 0 P Y (Fin.last u) l ∧ MetricHalf 0 Y P (Fin.last u) r ∧
      word (fun _ => P) (xs ++ [(m,X)]) =
        word (fun _ => P) l ++
        (word (fun _ => Y) (r ++ [(Fin.last u,P)])).reverse ++ [edge P X] := by
  have enough : 2 ≤ n := by omega
  obtain ⟨Y,py,xy,final⟩ := home (ofShortest h.last h.idle h.legal enough h.value) enough
  have sz : u+1 ≤ n := by omega
  obtain ⟨legal, board, letters, _⟩ := Metric.project sz (b := fun _ => P)
    (fun _ => rfl) ((legalPath_append ..).mp h.legal).1
  have fixed : outer (u+1) xs = xs := by
    apply List.filter_eq_self.mpr
    intro a ha
    have diff : a.1 ≠ m := fun eq => h.idle ⟨a,ha,eq⟩
    have last := h.last
    exact decide_eq_true (by omega)
  rw [fixed] at letters
  have endAt : run (fun _ => P) (trim (u+1) xs) = fun _ => Y := by
    funext i
    exact (board i).trans (final _ (by simp; omega))
  have len : (trim (u+1) xs).length = frameStewart (0+3) (u+1) := by
    rw [trim_length, fixed, ← frameStewart_distance]
    have cost := h.cost
    rw [congrArg (distance 0) nu, price] at cost
    omega
  obtain ⟨l, mid, r, eq, _, forward, backward, _, _, reverse⟩ :=
    splitFull (i := 0) (m := Fin.last u) rfl py legal endAt len
  refine ⟨Y, l, r, py, xy, forward, backward, ?_⟩
  rw [word_append _ xs, ← letters, eq, word_append, reverse, List.reverse_reverse]
  simp [word, h.source]

private theorem chainEnd {w : Word 3} {a b k : Nat}
    (h : Chain (read w) (fun _ => True) k a b)
    (lt : b < w.length) (pos : k ≠ 0) : Chain (read w) (fun _ => True) k a w.length := by
  induction h with
  | nil => contradiction
  | @step k a b c ab full rest ih =>
    by_cases e : k = 0
    · subst k
      cases rest
      refine .step (Nat.le_trans ab (Nat.le_of_lt lt)) ?_ (.nil _)
      intro x z px pz ne
      obtain ⟨j,jlo,jhi,hit⟩ := full x z px pz ne
      exact ⟨j,jlo,Nat.le_trans jhi (Nat.le_of_lt lt),hit⟩
    · exact .step ab full (ih lt e)

/-- The terminal endpoint of a pattern is allowed to be the list length,
although individual observations use zero-based indices. -/
private theorem finishAt {w : Word 3} {k a b : Nat}
    (h : Pattern (read w) (fun _ => True) P k a b) (lt : b < w.length) :
    Pattern (read w) (fun _ => True) P k a w.length := by
  obtain ⟨c,lo,star,chain⟩ := h
  by_cases eq : k = 0
  · subst k
    cases chain
    refine ⟨_, Nat.le_trans lo (Nat.le_of_lt lt), ?_, .nil _⟩
    intro z hz ne
    obtain ⟨j,jlo,jhi,hit⟩ := star z hz ne
    exact ⟨j,jlo, Nat.le_trans jhi (Nat.le_of_lt lt), hit⟩
  · exact ⟨c,lo,star,chainEnd chain lt eq⟩

private theorem pivotWord {p : Nat} {A D : Fin p} {ys : List (Move n p)}
    (src : run (fun _ => A) ys m = A) :
    word (fun _ => A) (ys ++ [(m,D)]) = word (fun _ => A) ys ++ [edge A D] := by
  simp [word_append,word,src]

private def joined (P X Y : Fin 3) (U V : Word 3) : Word 3 :=
  (U ++ (V ++ [edge P Y]).reverse) ++ [edge P X]

private theorem hit_lt {w : Word 3} {i : Nat} {e : Edge 3}
    (h : read w i e) : i < w.length := (List.getElem?_eq_some_iff.mp h).choose

private theorem front {U V : Word 3} {j : Nat} {e : Edge 3}
    (h : read (U ++ [edge P Y]) j e) : read (joined P X Y U V) j e := by
  have lt := hit_lt h
  unfold joined Coverage.read
  rw [List.reverse_append, List.reverse_singleton, ← List.append_assoc,
    List.getElem?_append_left (by simp only [List.length_append] at lt ⊢; omega),
    List.getElem?_append_left lt]
  exact h

private theorem back {U V : Word 3} {j : Nat} {e : Edge 3}
    (h : read (V ++ [edge P Y]) j e) :
    read (joined P X Y U V) (U.length + V.length - j) e := by
  have lt := hit_lt h
  simp only [List.length_append, List.length_cons, List.length_nil] at lt
  unfold joined Coverage.read
  rw [List.getElem?_append_left (by
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil]; omega),
    List.getElem?_append_right (by omega), List.getElem?_reverse' (j := j) (by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
  exact h

private theorem finalLetter {U V : Word 3} :
    read (joined P X Y U V) (U.length+V.length+1) (edge P X) := by
  unfold joined Coverage.read
  rw [List.getElem?_append_right (by simp only [List.length_append, List.length_reverse,
    List.length_cons, List.length_nil]; omega)]
  simp [Nat.add_assoc]

private theorem central {U V : Word 3} :
    read (joined P X Y U V) U.length (edge P Y) := by
  apply front
  simp [Coverage.read]

private theorem shape {u : Nat} (h : MetricHalf 0 P X m xs) (nu : n = (u+1)+1) :
    ∃ (Y : Fin 3) (l r : List (Move (u+1) 3)),
      P ≠ Y ∧ X ≠ Y ∧
      MetricHalf 0 P Y (Fin.last u) l ∧ MetricHalf 0 Y P (Fin.last u) r ∧
      word (fun _ => P) (xs ++ [(m,X)]) =
        joined P X Y (word (fun _ => P) l) (word (fun _ => Y) r) := by
  obtain ⟨Y,l,r,py,xy,left,right,eq⟩ := splitThree h nu
  refine ⟨Y,l,r,py,xy,left,right,?_⟩
  rw [eq, pivotWord right.source, edge_symm Y P]
  rfl

private theorem baseStar {U V : Word 3} (px : P ≠ X) (py : P ≠ Y) (xy : X ≠ Y) :
    Star (read (joined P X Y U V)) (fun _ => True) P 0 (U.length+V.length+1) := by
  intro z _ pz
  have cases : z = X ∨ z = Y := by omega
  rcases cases with rfl | rfl
  · exact ⟨_, Nat.zero_le _, Nat.le_refl _, finalLetter⟩
  · exact ⟨_, Nat.zero_le _, by omega, central⟩

private theorem stackPattern {U V : Word 3} {k : Nat}
    (px : P ≠ X) (py : P ≠ Y) (xy : X ≠ Y)
    (left : Pattern (read (U ++ [edge P Y])) (fun _ => True) P k 0 U.length)
    (right : Pattern (read (V ++ [edge P Y])) (fun _ => True) Y k 0 V.length) :
    Pattern (read (joined P X Y U V)) (fun _ => True) P (2*k+1) 0
      (U.length+V.length+1) := by
  have start : Pattern (read (joined P X Y U V)) (fun _ => True) P k 0 U.length :=
    map_pattern id (fun _ _ h => h) (fun _ _ h => front h) left
  apply splice start right (fun j => U.length+V.length-j)
    (fun _ _ h => by omega) (fun _ _ h => back h) (by omega) (by omega)
  apply pair (s := P) (z := X)
  · intro z hz
    change True ∧ z ≠ Y at hz
    omega
  · exact ⟨_, by split <;> omega, Nat.le_refl _, finalLetter⟩

private theorem patternCore (h : MetricHalf 0 P X m xs)
    (ht : 2 ≤ t) (lo : t ≤ n) (hi : n ≤ t+1) :
    Pattern (read (word (fun _ => P) (xs ++ [(m,X)]))) (fun _ => True)
      P (2^(t-2)-1) 0 xs.length := by
  induction t using Nat.strongRecOn generalizing n P X with
  | ind t ih =>
    obtain ⟨u,nu⟩ : ∃ u, n = (u+1)+1 := ⟨n-2, by omega⟩
    obtain ⟨Y,l,r,py,xy,left,right,eq⟩ := shape h nu
    have len := congrArg List.length eq
    simp only [joined, length_word, List.length_append, List.length_reverse,
      List.length_cons, List.length_nil] at len
    rw [eq, show xs.length =
      (word (fun _ => P) l).length+(word (fun _ => Y) r).length+1 by
        simp only [length_word]; omega]
    by_cases tiny : t = 2
    · subst t
      exact ⟨_, Nat.zero_le _, baseStar h.ne py xy, .nil _⟩
    have leftPat := ih (t-1) (by omega) left (by omega) (by omega) (by omega)
    have rightPat := ih (t-1) (by omega) right (by omega) (by omega) (by omega)
    rw [pivotWord left.source, ← length_word (fun _ => P) l] at leftPat
    rw [pivotWord right.source, ← length_word (fun _ => Y) r, edge_symm Y P] at rightPat
    rw [← number (show 3 ≤ t by omega)]
    exact stackPattern h.ne py xy leftPat rightPat

/-- The three-peg pattern, with boundary times on the original edge word. -/
theorem pattern (h : MetricHalf 0 P X m xs)
    (ht : 2 ≤ t) (lo : start 0 t ≤ n) (hi : n ≤ start 0 (t+1)) :
    let w := word (fun _ => P) (xs ++ [(m,X)])
    Pattern (read w) (fun _ => True) P (2^(t-2)-1) 0 w.length := by
  rw [start] at lo hi
  exact finishAt (patternCore h ht lo hi) (by simp)

/-- Keep all three peg pairs on and after the first move of the
penultimate disk. This uses the reverse star and the last edge. -/
theorem full (h : MetricHalf 0 P X m xs) (large : 3 ≤ n)
    {a : Nat} (atPivot : distance 0 (n-1) = 2*a+1) :
    let w := word (fun _ => P) (xs ++ [(m,X)])
    Full (read w) (fun _ => True) a w.length := by
  obtain ⟨u,nu⟩ : ∃ u, n = (u+1)+1 := ⟨n-2, by omega⟩
  obtain ⟨Y,l,r,py,xy,left,right,eq⟩ := shape h nu
  have px := h.ne
  let U := word (fun _ => P) l
  let V := word (fun _ => Y) r
  have mark : a = U.length := by
    rw [show n-1=u+1 by omega, left.cost] at atPivot
    simp only [U, length_word]; omega
  have st := patternCore (t := u+1) right (by omega) (by omega) (by omega)
  rw [pivotWord right.source, edge_symm Y P] at st
  obtain ⟨c,_,star,chain⟩ := st
  change Full (read _) _ a _
  rw [eq,mark]
  apply add_star (y := Y)
  · intro z hz ne
    obtain ⟨j,_,hi,hit⟩ := star z hz ne
    have jv : j ≤ V.length := by
      simp only [V,length_word]
      exact Nat.le_trans hi chain.le
    refine ⟨_, ?_, ?_, back hit⟩
    · change U.length ≤ U.length+V.length-j
      omega
    · simp only [joined,List.length_append,List.length_reverse,List.length_cons,List.length_nil]
      omega
  · apply pair (s := P) (z := X)
    · intro z hz
      change True ∧ z ≠ Y at hz
      omega
    · refine ⟨_, ?_, ?_, finalLetter⟩
      · simp only [U]; omega
      · simp only [joined,List.length_append,List.length_reverse,List.length_cons,List.length_nil]
        omega

/-- The physical split on three pegs. The equality of the initial
length is forced by tightness even without a metric assumption. -/
structure ThreeCut (P X Y : Fin 3) (m d : Fin n)
    (xs pre tail : List (Move n 3)) : Prop where
  rank : d.val+2=n
  source : Y ≠ P
  target : Y ≠ X
  eq : xs = pre ++ (d,Y) :: tail
  early : ∀ a ∈ pre, a.1 < d
  idle : ¬ Visits tail d
  price : distance 0 (d.val+1) = 2*pre.length+1
  active : Active 0 n (fun _ => True)
    (word (fun _ => P) (xs ++ [(m,X)])) pre.length
    (word (run (fun _ => P) pre) (((d,Y)::tail) ++ [(m,X)]))

theorem threeCut (h : Half 0 P X m xs) (large : 2 ≤ n) :
    ∃ d Y pre tail, ThreeCut P X Y m d xs pre tail := by
  let d : Fin n := ⟨n-2,by omega⟩
  have rank : d.val+2=n := by simp only [d]; omega
  have last := h.last
  have dm : d < m := by omega
  have px := distinct h
  have hit : Visits xs d := by
    apply Classical.byContradiction
    intro nv
    exact (h.clear d dm).1 (run_stationary _ _ _ (fun a ha e => nv ⟨a,ha,e⟩))
  obtain ⟨pre,Y,tail,rfl,clean⟩ := first_disk_move d xs hit
  let c : Board n 3 := fun _ => P
  let b := run c pre
  let V := word b (((d,Y)::tail) ++ [(m,X)])
  have leg := h.legal
  rw [List.append_assoc] at leg
  obtain ⟨lp,rest⟩ := (legalPath_append ..).mp leg
  have lr : LegalPath b ((d,Y)::tail) := ((legalPath_append ..).mp rest).1
  have early : ∀ a ∈ pre, a.1 < d := by
    intro a ha
    have diff := clean a ha
    have small : a.1 ≠ m := fun eq => h.idle ⟨a,List.mem_append_left _ ha,eq⟩
    omega
  have src : b d = P := run_stationary _ _ _ clean
  have py : P ≠ Y := fun eq => lr.1.1 (src.trans eq)
  have pstep : LegalPath c (pre ++ [(d,Y)]) :=
    (legalPath_append ..).mpr ⟨lp,lr.1,trivial⟩
  let f : Fin (d.val+1) → Fin n := Fin.castLE d.isLt
  have vis : Visits ([] ++ (pre ++ [(d,Y)])) (f (Fin.last d.val)) :=
    ⟨(d,Y), by simp, rfl⟩
  have low := tower_at_visit f (fun _ _ lt => lt) c [] (pre ++ [(d,Y)]) pstep vis P
    (Reach.refl _) (tower_lower 0 _)
  simp only [List.length_append,List.length_cons,List.length_nil] at low
  have cover (j : Fin n) : Visits (((d,Y)::tail) ++ [(m,X)]) j := by
    rw [visits_append]
    by_cases jm : j = m
    · exact .inr ⟨_,List.mem_cons_self,jm.symm⟩
    have vd : Visits ((d,Y)::tail) d := ⟨_,List.mem_cons_self,rfl⟩
    by_cases jd : j = d
    · exact .inl (jd.symm ▸ vd)
    apply Or.inl
    apply active_after _ _ lr (show j < d by omega) vd
    have cj := h.clear j (by omega)
    have cd := h.clear d dm
    dsimp only [b,c]
    rw [← run_append]
    omega
  have play : Plays n V := ⟨b,_,rest,cover,rfl⟩
  have test := h.tight
  rw [List.append_assoc, word_append _ pre] at test
  have up := test V play (List.sublist_append_right ..)
  have relation : distance 0 n = 2*distance 0 (d.val+1)+1 := by
    rw [← congrArg (distance 0) rank]; exact price _
  simp only [V, b, c, length_word, List.length_append] at up
  have exactPrice : distance 0 (d.val+1) = 2*pre.length+1 := by omega
  have no : ¬ Visits tail d := by
    intro later
    have keep (j : Fin n) : Visits (tail ++ [(m,X)]) j := by
      have seen := cover j
      rw [List.cons_append,visits_cons] at seen
      rcases seen with e | seen
      · change d = j at e
        exact (visits_append ..).mpr (.inl (e ▸ later))
      · exact seen
    have shorter : Plays n (word (place b d Y) (tail ++ [(m,X)])) :=
      ⟨_,_,rest.2,keep,rfl⟩
    have incl : (word (place b d Y) (tail ++ [(m,X)])).Sublist
        (word b (((d,Y)::tail) ++ [(m,X)])) :=
      .cons _ (.refl _)
    have bad := test _ shorter (incl.trans (List.sublist_append_right ..))
    simp only [length_word,List.length_append,List.length_cons,List.length_nil] at bad
    omega
  have target : Y ≠ X := by
    have off := (h.clear d dm).2
    rw [run_append,run,run_stationary _ _ _ (fun a ha e => no ⟨a,ha,e⟩)] at off
    simpa [place] using off
  refine ⟨d,Y,pre,tail,rank,py.symm,target,rfl,early,no,exactPrice,play,?_,?_,?_⟩
  · rw [List.append_assoc,word_append _ pre,← length_word (fun _ => P) pre,List.drop_left]
    exact .refl _
  · intro z _ away
    have := three_off_size play away
    omega
  · rw [List.append_assoc,word_append _ pre]
    simp only [length_word,List.length_append]
    omega

private theorem toPrefix {d : Fin n} {pre tail : List (Move n 3)}
    (h : Half 0 P X m xs) (cut : ThreeCut P X Y m d xs pre tail) :
    MetricHalf 0 P Y (Fin.last d.val) (trim (d.val+1) pre) ∧
    word (fun _ => P) (trim (d.val+1) pre ++ [(Fin.last d.val,Y)]) =
      (word (fun _ => P) (xs ++ [(m,X)])).take (pre.length+1) := by
  have leg := ((legalPath_append ..).mp h.legal).1
  rw [cut.eq] at leg
  have initial := ((legalPath_append ..).mp leg).1
  have start : LegalPath (fun _ => P) (pre ++ [(d,Y)]) :=
    (legalPath_append ..).mpr ⟨initial, ((legalPath_append ..).mp leg).2.1, trivial⟩
  obtain ⟨projected, _, fullWord, _⟩ := Metric.project d.isLt (b := fun _ => P)
    (fun _ => rfl) start
  have eq : trim (d.val+1) (pre ++ [(d,Y)]) =
      trim (d.val+1) pre ++ [(Fin.last d.val,Y)] := by
    rw [trim_append,trim_keep (a := (d,Y)) (Nat.lt_succ_self _)]
    rfl
  rw [eq] at projected fullWord
  have kept : outer (d.val+1) pre = pre := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact decide_eq_true (by have := cut.early a ha; omega)
  have keepAll : outer (d.val+1) (pre ++ [(d,Y)]) = pre ++ [(d,Y)] := by
    simpa [outer] using kept
  rw [keepAll] at fullWord
  refine ⟨⟨rfl, ?_, projected, ?_⟩, ?_⟩
  · rw [trim_visits d.isLt]
    rintro ⟨a,ha,eq⟩
    exact (Fin.ne_of_lt (cut.early a ha)) eq
  · rw [trim_length, kept]
    exact cut.price
  · rw [fullWord, cut.eq, show (pre ++ (d,Y)::tail) ++ [(m,X)] =
      (pre ++ [(d,Y)]) ++ (tail ++ [(m,X)]) by simp,word_append _ (pre ++ [(d,Y)]),
      show pre.length+1 = (word (fun _ => P) (pre ++ [(d,Y)])).length by simp,
      List.take_left]

/-- The active suffix and the pattern through its first action.
The extra coverage on the suffix is needed only for metric halves. -/
theorem tightAt {d : Fin n} {pre tail : List (Move n 3)}
    (cut : ThreeCut P X Y m d xs pre tail)
    (h : Half 0 P X m xs) (ht : 3 ≤ t)
    (lo : start 0 t ≤ n) (hi : n ≤ start 0 (t+1)) :
    let w := word (fun _ => P) (xs ++ [(m,X)])
    let a := pre.length
    ∃ V, a < w.length ∧ Active 0 n (fun _ => True) w a V ∧
      Pattern (read (w.take (a+1))) (fun _ => True) P (2^(t-3)-1) 0 (a+1) ∧
      (distance 0 n = 2*xs.length+1 → Full (read w) (fun _ => True) a w.length) := by
  rw [start] at lo hi
  have rank := cut.rank
  obtain ⟨first,letters⟩ := toPrefix h cut
  have lt : pre.length < (word (fun _ => P) (xs ++ [(m,X)])).length := by
    rw [cut.eq]
    simp
  refine ⟨_,lt,cut.active,?_,?_⟩
  · have pat := pattern (t := t-1) first (by omega)
      (by rw [start]; omega) (by rw [start]; omega)
    dsimp only at pat
    rw [letters,List.length_take,Nat.min_eq_left (by omega)] at pat
    exact pat
  · intro cost
    exact full ⟨h.last,h.idle,h.legal,cost⟩ (by omega)
      (by rw [show n-1 = d.val+1 by omega,cut.price])

theorem tight (h : Half 0 P X m xs) (ht : 3 ≤ t)
    (lo : start 0 t ≤ n) (hi : n ≤ start 0 (t+1)) :
    let w := word (fun _ => P) (xs ++ [(m,X)])
    ∃ a V, a < w.length ∧ Active 0 n (fun _ => True) w a V ∧
      Pattern (read (w.take (a+1))) (fun _ => True) P (2^(t-3)-1) 0 (a+1) ∧
      (distance 0 n = 2*xs.length+1 → Full (read w) (fun _ => True) a w.length) := by
  obtain ⟨d,Y,pre,tail,cut⟩ := threeCut h (by rw [start] at lo; omega)
  exact ⟨pre.length, tightAt cut h ht lo hi⟩

private theorem firstEdge {p : Nat} {A D E : Fin p} {d : Fin n}
    {ys as bs : List (Move n p)}
    (eq : ys = as ++ (d,D) :: bs) (early : ∀ a ∈ as, a.1 < d) :
    edge A D ∈ word (fun _ => A) (ys ++ [(m,E)]) := by
  have src : run (fun _ => A) as d = A :=
    run_stationary _ _ _ (fun a ha => Fin.ne_of_lt (early a ha))
  rw [eq, word_append, word_append, word]
  exact List.mem_append_left _ (List.mem_append_right _ (by simp [src]))

theorem startTwo (j : Nat) : start j 2 = j+2 := by
  have one (i : Nat) : start i 1 = 1 := by
    induction i with
    | zero => rw [start]
    | succ i ih => rw [start, start, ih]
  induction j with
  | zero => rw [start]
  | succ j ih => rw [start, one, ih]; omega

/-- The first cut gives one edge out of the source, and its tight
upper projection supplies all remaining edges. -/
theorem initialEdges {j : Nat} {A D : Fin (j+3)} {ys : List (Move n (j+3))}
    (h : Half j A D m ys) (lo : start j 2 ≤ n) (hi : n ≤ start j 3)
    (z : Fin (j+3)) (ne : A ≠ z) :
    edge A z ∈ word (fun _ => A) (ys ++ [(m,D)]) := by
  induction j generalizing n with
  | zero =>
    obtain ⟨d,Y,as,bs,cut⟩ := threeCut h (by rw [start] at lo; exact lo)
    have y := cut.source
    have y' := cut.target
    have diff := distinct h
    have cases : z = Y ∨ z = D := by omega
    rcases cases with rfl | rfl
    · exact firstEdge cut.eq cut.early
    · rw [pivotWord (source h)]
      exact List.mem_append_right _ List.mem_cons_self
  | succ j ih =>
    have enough := lo
    rw [startTwo] at enough
    have last := h.last
    obtain ⟨d,Y,as,bs,cut⟩ := h.firstCut (by omega)
    by_cases eq : z = Y
    · subst z
      exact firstEdge cut.eq cut.early
    obtain ⟨r,size⟩ : ∃ r : Nat, r = d.val+1 := ⟨_,rfl⟩
    obtain ⟨k, nk⟩ := Nat.exists_eq_add_of_le (show r ≤ n by omega)
    subst n
    obtain ⟨a,vs,inner⟩ := cut.upperHalf h size
    obtain ⟨_,_,small,big⟩ := cut.cells (t := 1) lo hi
    rw [←size, Nat.add_sub_cancel_left] at small big
    have az : omitPeg Y A ≠ omitPeg Y z := by
      intro same
      have e := congrArg (liftPeg Y) same
      rw [lift_omit _ _ cut.source.symm,lift_omit _ _ eq] at e
      exact ne e
    have seen := ih inner.half small big _ az
    apply (high_sub r _ _).subset
    rw [←inner.fullWord]
    apply List.mem_map.mpr
    refine ⟨_,seen,?_⟩
    rw [rename_edge, lift_omit _ _ cut.source.symm, lift_omit _ _ eq]

/-- The base level requires only the source star. -/
theorem initial {j : Nat} {A D : Fin (j+3)} {ys : List (Move n (j+3))}
    (h : MetricHalf j A D m ys)
    (lo : start j 2 ≤ n) (hi : n ≤ start j 3) :
    let w := word (fun _ => A) (ys ++ [(m,D)])
    Pattern (read w) (fun _ => True) A (2^(2-2)-1) 0 w.length := by
  have enough : j+2 ≤ n := by rw [←startTwo]; exact lo
  have half := ofShortest h.last h.idle h.legal enough h.value
  refine ⟨_,Nat.zero_le _, ?_,.nil _⟩
  intro z _ ne
  obtain ⟨i,seen⟩ := List.mem_iff_getElem?.mp (initialEdges half lo hi z ne)
  exact ⟨i,Nat.zero_le _,Nat.le_of_lt (List.getElem?_eq_some_iff.mp seen).choose,seen⟩

end Hanoi.Replay.Base
