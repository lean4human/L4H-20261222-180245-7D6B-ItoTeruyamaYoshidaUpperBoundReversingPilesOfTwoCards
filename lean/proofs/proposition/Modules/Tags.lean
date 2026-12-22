import Reorder

def tagStart (m : ℕ) : ItBoard := fun i =>
  (2*(m+1-i),2*(m+1-i)+1)

def tagLabel (x : ℕ) : ℕ := x/2

theorem tagStart_rel (m : ℕ) : RelBoard m tagLabel (tagStart m) (itStart m) := by
  intro i hi him
  unfold mapBoard tagStart tagLabel itStart
  exact Prod.ext (by omega) (by omega)

theorem tagStart_nodup (m : ℕ) : (boardCards m (tagStart m)).Nodup := by
  classical
  unfold boardCards tagStart
  suffices ∀ s ⊆ Finset.range m,
      (∑ i ∈ s, ({2*(m+1-(i+1)),2*(m+1-(i+1))+1} : Multiset ℕ)).Nodup from
    this _ (fun _ h => h)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hin ih =>
    intro hs
    have hi : i < m := Finset.mem_range.mp (hs (Finset.mem_insert_self _ _))
    have hs' : s ⊆ Finset.range m := fun j hj => hs (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hin, Multiset.nodup_add]
    refine ⟨?_,ih hs',?_⟩
    · simp
    · apply Multiset.disjoint_left.mpr
      intro a ha hb
      simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at ha
      rw [Multiset.mem_sum] at hb
      obtain ⟨j,hj,hja⟩ := hb
      have hjm : j < m := Finset.mem_range.mp (hs' hj)
      simp only [Multiset.insert_eq_cons,Multiset.mem_cons,Multiset.mem_singleton] at hja
      have hij : i ≠ j := fun h => hin (h ▸ hj)
      rcases ha with rfl | rfl <;> rcases hja with h | h <;> omega

theorem boardCards_member {m : ℕ} {p : ItBoard} {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    (p i).1 ∈ boardCards m p ∧ (p i).2 ∈ boardCards m p := by
  unfold boardCards
  have he : i-1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_erase_add _ _ he, show i-1+1=i by omega]
  simp

theorem boardCards_nodup_pair {m : ℕ} {p : ItBoard} (h : (boardCards m p).Nodup)
    {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m) : (p i).1 ≠ (p i).2 := by
  unfold boardCards at h
  have he : i-1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_erase_add _ _ he, show i-1+1=i by omega,Multiset.nodup_add] at h
  simpa using h.2.1

theorem tagFinish_pair {m : ℕ} {p : ItBoard} (hp : RelBoard m tagLabel p itGoal)
    (hn : (boardCards m p).Nodup) :
    sameBoard m p (fun j => (2*j,2*j+1)) := by
  intro i hi him
  have he := hp i hi him
  change ((p i).1/2,(p i).2/2) = (i,i) at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  have hne := boardCards_nodup_pair hn hi him
  change (p i).1/2=i at h₁
  change (p i).2/2=i at h₂
  change p i = (2*i,2*i+1) ∨ p i = (2*i+1,2*i)
  by_cases h : (p i).1=2*i
  · exact Or.inl (Prod.ext h (by omega))
  · exact Or.inr (Prod.ext (by omega) (by omega))
