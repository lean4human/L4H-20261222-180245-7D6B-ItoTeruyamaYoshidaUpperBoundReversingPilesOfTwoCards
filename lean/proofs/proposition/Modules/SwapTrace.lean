import WaveBoard

inductive ItoTrace (r : ItBoard → ItBoard → Prop) : ℕ → ItBoard → ItBoard → Prop
  | refl (p) : ItoTrace r 0 p p
  | step {k p q z} : r p q → ItoTrace r k q z → ItoTrace r (k+1) p z

theorem ItoTrace.trans {r k l p q z} (hp : ItoTrace r k p q) (hq : ItoTrace r l q z) :
    ItoTrace r (k+l) p z := by
  induction hp with
  | refl => simpa using hq
  | step h _ ih => simpa only [Nat.succ_add] using ItoTrace.step h (ih hq)

def itIndexedSwap (n : ℕ) (p q : ItBoard) : Prop :=
  ∃ i, 1 ≤ i ∧ i < n ∧ q = itRightWave p i (i+1)

theorem itWave_trace {n a b : ℕ} {p : ItBoard} (ha : 1 ≤ a) (hb : b ≤ n) (hab : a ≤ b) :
    ItoTrace (itIndexedSwap n) (b-a) p (itRightWave p a b) := by
  revert ha p
  induction hab using Nat.decreasingInduction with
  | self =>
    intro p _
    rw [itRightWave_same,Nat.sub_self]
    exact ItoTrace.refl _
  | of_succ i hi ih =>
    intro p hai
    have h := ItoTrace.step
      (show itIndexedSwap n p (itRightWave p i (i+1)) from ⟨i,hai,by omega,rfl⟩)
      (ih (p := itRightWave p i (i+1)) (by omega))
    rw [itRightWave_composition (by omega : i < b)] at h
    convert h using 1
    omega

theorem itIndexedSwap_map {n m : ℕ} {p q : ItBoard} (hn : m ≤ n)
    (h : itIndexedSwap m p q) (base : ItBoard) (f : ℕ → ℕ) :
    itIndexedSwap n
      (fun i => if i ≤ m then ((f (p i).1),(f (p i).2)) else base i)
      (fun i => if i ≤ m then ((f (q i).1),(f (q i).2)) else base i) := by
  obtain ⟨i,hi,him,rfl⟩ := h
  refine ⟨i,hi,by omega,?_⟩
  funext j
  unfold itRightWave
  by_cases h₁ : j=i
  · subst j
    simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true]
  by_cases h₂ : j=i+1
  · subst j
    simp (disch := omega) only [ite_eq_left,ite_eq_right,ite_true]
  · by_cases hm : j ≤ m <;> simp (disch := omega) only [ite_eq_left,ite_eq_right]

theorem firstSweepCount_step (n p : ℕ) (h : 2*(p+1) ≤ n) :
    p*(n-p) + (n-p-(p+1)) = (p+1)*(n-(p+1)) := by
  have hp : p ≤ n := by omega
  have hps : p+1 ≤ n := by omega
  have hq : p+1 ≤ n-p := by omega
  zify [hp,hps,hq]
  ring

theorem lastSweepCount_step (l : ℕ) (h : 2 ≤ l) :
    l-(l+1)/2 + ((l-1)/2)*((l-1+1)/2) = (l/2)*((l+1)/2) := by
  have hsum : l-(l+1)/2 = l/2 := by omega
  have ht : (l-1+1)/2 = l/2 := by omega
  have he : (l-1)/2 + 1 = (l+1)/2 := by omega
  rw [hsum,ht,← he,Nat.mul_add]
  ring
