import SwapTrace

def physicalCard (n : ℕ) (hn : 0 < n) (a : ℕ) : Fin n :=
  ⟨min (n-a) (n-1), by have := Nat.min_le_right (n-a) (n-1); omega⟩

def cardsOf {n : ℕ} (hn : 0 < n) (p : ItBoard) : PilePosition n :=
  fun i => {physicalCard n hn (p (i.val+1)).1, physicalCard n hn (p (i.val+1)).2}

theorem physicalCard_val {n a : ℕ} (hn : 0 < n) (ha : 1 ≤ a) :
    (physicalCard n hn a).val = n-a := min_eq_left (by omega)

theorem cardsOf_start {n : ℕ} (hn : 0 < n) : cardsOf hn (itStart n) = pileStart n := by
  funext i
  have he : physicalCard n hn (n+1-(i.val+1)) = i := by
    apply Fin.ext
    rw [physicalCard_val hn (by have := i.isLt; omega)]
    have := i.isLt
    omega
  simp only [cardsOf,itStart,he]
  rfl

theorem cardsOf_goal {n : ℕ} (hn : 0 < n) : cardsOf hn itGoal = pileGoal n := by
  funext i
  have he : physicalCard n hn (i.val+1) = i.rev := by
    apply Fin.ext
    rw [physicalCard_val hn (by omega),Fin.val_rev]
  simp only [cardsOf,itGoal,he]
  rfl

theorem twoCards_swap {n : ℕ} {p q : PilePosition n} {i j x y a b : Fin n}
    (hij : j.val = i.val+1) (hxy : x ≠ y)
    (hi : p i = {x,a}) (hj : p j = {y,b})
    (hqi : q i = {y,a}) (hqj : q j = {x,b})
    (hrest : ∀ k, k ≠ i → k ≠ j → q k = p k) :
    pileMove n p q := by
  refine ⟨i,j,hij,x,by simp [hi],y,by simp [hj],hxy,?_⟩
  have hne : i ≠ j := by intro h; rw [h] at hij; omega
  funext k
  by_cases hk : k = i
  · subst k
    simp [Function.update, hne, hi, hqi, Multiset.insert_eq_cons]
  by_cases hk' : k = j
  · subst k
    simp [Function.update, hj, hqj, Multiset.insert_eq_cons]
  · simp [Function.update,hk,hk',hrest k hk hk']

theorem itIndexedSwap_physical {n : ℕ} {p q : ItBoard} (hn : 0 < n)
    (h : itIndexedSwap n p q) :
    cardsOf hn p = cardsOf hn q ∨ pileMove n (cardsOf hn p) (cardsOf hn q) := by
  obtain ⟨i,hi,hin,rfl⟩ := h
  let a : Fin n := ⟨i-1,by omega⟩
  let b : Fin n := ⟨i,hin⟩
  have ha : a.val+1=i := by dsimp [a]; omega
  have hab : b.val=a.val+1 := ha.symm
  let x := physicalCard n hn (p i).2
  let y := physicalCard n hn (p (i+1)).1
  let z := physicalCard n hn (p i).1
  let w := physicalCard n hn (p (i+1)).2
  have hp₁ : cardsOf hn p a = {x,z} := by
    simp only [cardsOf,ha,x,z,Multiset.insert_eq_cons]
    exact Multiset.cons_swap _ _ _
  have hp₂ : cardsOf hn p b = {y,w} := rfl
  have hq₁ : cardsOf hn (itRightWave p i (i+1)) a = {y,z} := by
    simp (disch := omega) [cardsOf,itRightWave,ha,y,z]
  have hq₂ : cardsOf hn (itRightWave p i (i+1)) b = {x,w} := by
    change ({physicalCard n hn (itRightWave p i (i+1) (i+1)).1,
      physicalCard n hn (itRightWave p i (i+1) (i+1)).2} : Multiset (Fin n)) = _
    simp only [itRightWave,show i ≠ i+1 by omega,show i+1 ≠ i by omega,ite_false,ite_true]
    simp only [x,w,Multiset.insert_eq_cons]
    exact Multiset.cons_swap _ _ _
  have hrest (j : Fin n) (hja : j ≠ a) (hjb : j ≠ b) :
      cardsOf hn (itRightWave p i (i+1)) j = cardsOf hn p j := by
    have e₁ : j.val+1 ≠ i := by
      intro e
      exact hja (Fin.ext (by dsimp [a]; omega))
    have e₂ : j.val+1 ≠ i+1 := by
      intro e
      exact hjb (Fin.ext (by dsimp [b]; omega))
    simp only [cardsOf,itRightWave,show i ≠ i+1 by omega,e₁,e₂,
      show ¬(i < j.val+1 ∧ j.val+1 < i+1) by omega,ite_false]
  by_cases hx : x=y
  · left
    funext j
    by_cases hja : j=a
    · subst j; rw [hp₁,hq₁,hx]
    by_cases hjb : j=b
    · subst j; rw [hp₂,hq₂,hx]
    exact (hrest j hja hjb).symm
  · exact Or.inr (twoCards_swap hab hx hp₁ hp₂ hq₁ hq₂ hrest)

inductive PhysicalTrace (n : ℕ) : ℕ → PilePosition n → PilePosition n → Prop
  | refl (p) : PhysicalTrace n 0 p p
  | step {k p q z} : pileMove n p q → PhysicalTrace n k q z → PhysicalTrace n (k+1) p z

theorem ItoTrace.physical {n k : ℕ} {p q : ItBoard} (h : ItoTrace (itIndexedSwap n) k p q)
    (hn : 0 < n) : ∃ l ≤ k, PhysicalTrace n l (cardsOf hn p) (cardsOf hn q) := by
  induction h with
  | refl p => exact ⟨0,by omega,PhysicalTrace.refl _⟩
  | step h _ ih =>
    obtain ⟨l,hl,ht⟩ := ih
    rcases itIndexedSwap_physical hn h with he | hm
    · rw [he]
      exact ⟨l,by omega,ht⟩
    · exact ⟨l+1,by omega,PhysicalTrace.step hm ht⟩

theorem PhysicalTrace.witness {n k : ℕ} {p q : PilePosition n} (h : PhysicalTrace n k p q) :
    ∃ f : ℕ → PilePosition n, f 0 = p ∧ f k = q ∧ ∀ t < k, pileMove n (f t) (f (t+1)) := by
  induction h with
  | refl p => exact ⟨fun _ => p,rfl,rfl,by simp⟩
  | @step k p q z hm _ ih =>
    obtain ⟨f,hf,hz,hs⟩ := ih
    refine ⟨fun t => Nat.casesOn t p f,rfl,hz,?_⟩
    intro t ht
    cases t with
    | zero => simpa [hf] using hm
    | succ t => exact hs t (Nat.lt_of_succ_lt_succ ht)
