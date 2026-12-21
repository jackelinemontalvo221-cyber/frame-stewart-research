module

public import ShortLower
public import ShortBuild

@[expose] public section

/-!
# All midpoint boards up to the first triangular threshold

For n ≤ start i 3 and i+3 pegs, the optimal transfers are characterized
at the central cut by a static test. It depends on the prescribed board
only. No ordering of the auxiliary pegs has to be supplied.
-/

namespace Hanoi.Replay.Short
open Essential Propagation Metric Positions

set_option autoImplicit false

variable {n p i : Nat} {S T : Fin (i+3)} {c : Board n (i+3)} {m : Fin n}

theorem sufficient (last : m.val+1=n) (ne : S ≠ T) (hi : n ≤ start i 3)
    (h : Criterion S T m c) : Midpoint S T c := by
  obtain ⟨ms,path,done,len,idle⟩ := backward last h
  obtain ⟨xs,leg,board,letters,hit⟩ := backwards c ms path
  rw [done] at leg board
  have size := congrArg List.length letters
  simp only [length_word,List.length_reverse] at size
  have half : MetricHalf i S T m xs := by
    refine ⟨last,fun seen => idle ((hit m).mp seen),?_,?_⟩
    · apply (legalPath_append ..).mpr
      rw [board]
      refine ⟨leg,⟨?_,?_⟩,trivial⟩
      · exact fun eq => ne (h.source.symm.trans eq)
      · intro x lt
        simpa only [h.source] using h.clear x lt
    · have := price (by omega) hi
      omega
  obtain ⟨ys,legal,finish,length⟩ := Converse.extend half
  refine ⟨_,legal,finish,length,?_⟩
  rw [length,half.value,show (2*xs.length+1)/2 = xs.length by omega,List.take_left]
  exact board

/-- Static necessity and sufficiency for the prescribed actual board. -/
theorem criterion (last : m.val+1=n) (ne : S ≠ T) (hi : n ≤ start i 3) :
    Midpoint S T c ↔ Criterion S T m c := by
  refine ⟨?_,sufficient last ne hi⟩
  rintro ⟨moves,legal,finish,length,rfl⟩
  obtain ⟨left,right,_,split,_,half,_⟩ := splitFull last ne legal finish length
  have take : moves.take (moves.length/2) = left := by
    rw [length,half.value,show (2*left.length+1)/2 = left.length by omega,
      split,List.take_left]
  rw [take]
  exact (necessary half hi).1

/-- Number of auxiliary columns with bottom rank strictly below d. -/
noncomputable def earlierColumns (b : Board n p) (d : Fin n) :=
  count (fun x => x < d ∧ bottom b x = x)

/-- Total number of disks on those columns. -/
noncomputable def earlierDisks (b : Board n p) (d : Fin n) :=
  count (fun x => bottom b x < d)

/-- Here d.val+1 is the one-based bottom rank b_j, and
earlierColumns b d + 1 is the one-based column number j. -/
theorem room_iff (b : Board n p) (d : Fin n) :
    count (Waiting (bottom b) d) + 2 ≤ p ↔
      d.val+1 + (earlierColumns b d+1) ≤ p + earlierDisks b d := by
  let pending := fun x => x < d ∧ d ≤ bottom b x
  have w : count (Waiting (bottom b) d) = earlierColumns b d + count pending := by
    apply count_union_disjoint
    · intro x; unfold Waiting pending; omega
    · intro x h1 h2; unfold pending at h2; omega
  have r : d.val = earlierDisks b d + count pending := by
    have all : count (fun x : Fin n => x.val < d.val) = d.val := count_lt (by omega)
    refine all.symm.trans ?_
    apply count_union_disjoint
    · intro x; have := (bottom_spec b).le x; unfold pending; omega
    · intro x h1 h2; unfold pending at h2; omega
  omega

/-- Written without a column enumeration, the condition at each bottom
is b_j + j ≤ p + ∑_{k<j} c_k. All auxiliary columns must be occupied
when n ≥ p-1. -/
theorem byColumns (last : m.val+1=n) (ne : S ≠ T) (lo : i+2 ≤ n)
    (hi : n ≤ start i 3) :
    Midpoint S T c ↔ Ready S T m c ∧ count (fun x => bottom c x = x) = i+2 ∧
      ∀ d, d < m → bottom c d = d →
        d.val+1 + (earlierColumns c d+1) ≤ i+3 + earlierDisks c d := by
  rw [criterion last ne hi]
  have len : min n (i+3-1) = i+2 := by omega
  constructor
  · intro h
    exact ⟨h.toReady,h.used.trans len,fun d lt eq => (room_iff c d).mp (h.room d lt eq)⟩
  · rintro ⟨ready,used,test⟩
    exact ⟨ready,used.trans len.symm,fun d lt eq => (room_iff c d).mpr (test d lt eq)⟩


/-- Counting bottom disks includes m. Thus p-1 of them means occupation
of every auxiliary peg, in addition to S. -/
theorem occupied_iff (last : m.val+1=n) (ne : S ≠ T) (h : Ready S T m c) :
    count (fun x => bottom c x = x) = i+2 ↔
      ∀ Y, Y ≠ S → Y ≠ T → ∃ d < m, c d = Y := by
  let ds := ranks (fun x => bottom c x = x)
  let pegs := T :: ds.map c
  have floor := bottom_spec c
  have nd : pegs.Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro ht
      obtain ⟨d,_,eq⟩ := List.mem_map.mp ht
      by_cases dm : d = m
      · rw [dm,h.source] at eq
        contradiction
      exact (h.clear d (by omega)).2 eq
    · apply List.pairwise_map.mpr
      apply (ranks_sorted _).imp_of_mem
      intro x y hx hy lt eq
      have same := floor.inj
        ((mem_ranks (A := fun z => bottom c z = z)).mp hx)
        ((mem_ranks (A := fun z => bottom c z = z)).mp hy) eq
      omega
  have size : pegs.length = count (fun x => bottom c x = x) + 1 := by
    simp only [pegs,List.length_cons,List.length_map,ds,count]
  constructor
  · intro full Y ys yt
    have mem : Y ∈ pegs := by
      apply Classical.byContradiction
      intro off
      have longer := (List.nodup_cons.mpr ⟨off,nd⟩).length_le_of_subset
        (l₂ := List.finRange (i+3)) (fun {_} _ => List.mem_finRange _)
      rw [List.length_cons,List.length_finRange] at longer
      omega
    obtain ⟨d,_,eq⟩ := List.mem_map.mp ((List.mem_cons.mp mem).resolve_left yt)
    have diff : d ≠ m := by
      intro dm
      rw [dm,h.source] at eq
      exact ys eq.symm
    exact ⟨d,by omega,eq⟩
  · intro full
    have cover : List.finRange (i+3) ⊆ pegs := by
      intro Y _
      by_cases yt : Y = T
      · subst Y; exact List.mem_cons_self
      apply List.mem_cons_of_mem
      apply List.mem_map.mpr
      have some : ∃ d, c d = Y := by
        by_cases ys : Y = S
        · exact ⟨m,h.source.trans ys.symm⟩
        obtain ⟨d,_,eq⟩ := full Y ys yt
        exact ⟨d,eq⟩
      obtain ⟨d,eq⟩ := some
      exact ⟨bottom c d,mem_ranks.mpr (floor.fixed d),(floor.same d).trans eq⟩
    have small := nd.length_le_of_subset (l₂ := List.finRange (i+3))
      (fun {_} _ => List.mem_finRange _)
    have large := (List.nodup_finRange _).length_le_of_subset cover
    rw [List.length_finRange] at small large
    omega

/-- The column criterion with explicit occupation and physical peg
labels. Both endpoints of the interval are included. -/
theorem triangular (last : m.val+1=n) (ne : S ≠ T) (lo : i+2 ≤ n)
    (hi : n ≤ start i 3) :
    Midpoint S T c ↔ Ready S T m c ∧
      (∀ Y, Y ≠ S → Y ≠ T → ∃ d < m, c d = Y) ∧
      ∀ d, d < m → bottom c d = d →
        d.val+1 + (earlierColumns c d+1) ≤ i+3 + earlierDisks c d := by
  rw [byColumns last ne lo hi]
  exact ⟨fun ⟨h,used,test⟩ => ⟨h,(occupied_iff last ne h).mp used,test⟩,
    fun ⟨h,occupied,test⟩ => ⟨h,(occupied_iff last ne h).mpr occupied,test⟩⟩

/-- Up to p-1 disks the smaller disks merely need distinct auxiliary
pegs. Since the pivot stays on S, this is injectivity of the board. -/
theorem sparse (last : m.val+1=n) (ne : S ≠ T) (few : n ≤ i+2) :
    Midpoint S T c ↔ Ready S T m c ∧ ∀ x y, c x = c y → x = y := by
  have hi : n ≤ start i 3 := by
    rw [next_start i 2,Base.startTwo]
    omega
  rw [criterion last ne hi]
  have floor := bottom_spec c
  have len : min n (i+3-1) = n := by omega
  constructor
  · intro h
    have all (x : Fin n) : bottom c x = x := by
      apply Classical.byContradiction
      intro missing
      have bad := count_remove (A := fun y => ¬ bottom c y = y) missing
      have total := count_compl (fun y => bottom c y = y)
      rw [h.used,len] at total
      omega
    exact ⟨h.toReady,fun x y eq => floor.inj (all x) (all y) eq⟩
  · rintro ⟨ready,inj⟩
    have all (x : Fin n) : bottom c x = x := inj _ _ (floor.same x)
    refine ⟨ready,?_,?_⟩
    · have total := count_compl (fun y => bottom c y = y)
      rw [count_zero (A := fun y => ¬ bottom c y = y) (fun y h => h (all y))] at total
      omega
    · intro d lt _
      have eq : count (Waiting (bottom c) d) = d.val := by
        rw [← count_lt (n := n) (show d.val ≤ n by omega)]
        apply count_congr
        intro x
        exact ⟨fun h => h.1,fun h => ⟨h,.inl (all x)⟩⟩
      omega

end Hanoi.Replay.Short
