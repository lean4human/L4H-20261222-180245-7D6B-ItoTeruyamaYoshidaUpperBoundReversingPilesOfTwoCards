import SweepTrace

def mapBoard (f : ℕ → ℕ) (p : ItBoard) : ItBoard :=
  fun i => (f (p i).1, f (p i).2)

theorem mapBoard_wave (f : ℕ → ℕ) (p : ItBoard) (a b : ℕ) :
    mapBoard f (itRightWave p a b) = itRightWave (mapBoard f p) a b := by
  funext j
  unfold mapBoard itRightWave
  split_ifs <;> rfl

def RelBoard (n : ℕ) (f : ℕ → ℕ) (p q : ItBoard) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → mapBoard f p i = q i

theorem RelBoard.step {m : ℕ} {f : ℕ → ℕ} {p q : ItBoard}
    (h : RelBoard m f p q) {i : ℕ} (hi : 1 ≤ i) (him : i < m) :
    RelBoard m f (itRightWave p i (i+1)) (itRightWave q i (i+1)) := by
  intro j hj hjm
  rw [mapBoard_wave]
  unfold itRightWave
  by_cases hj₁ : j=i
  · subst j
    simp (disch := omega) only [ite_eq_right]
    rw [h _ (by omega) (by omega),h _ (by omega) (by omega)]
  by_cases hj₂ : j=i+1
  · subst j
    simp (disch := omega) only [ite_eq_right]
    rw [h _ (by omega) (by omega),h _ (by omega) (by omega)]
  · have hn : ¬ (i < j ∧ j < i+1) := by omega
    simp only [show i ≠ i+1 by omega, hj₁,hj₂,hn,ite_false]
    exact h j hj hjm

theorem itRightWave_away {p : ItBoard} {i j : ℕ}
    (h1 : j ≠ i) (h2 : j ≠ i+1) :
    itRightWave p i (i+1) j = p j := by
  simp only [itRightWave,show i ≠ i+1 by omega,h1,h2,show ¬(i < j ∧ j < i+1) by omega,ite_false]

theorem ItoTrace.lift {n m : ℕ} {f : ℕ → ℕ} {k : ℕ} {q r : ItBoard}
    (h : ItoTrace (itIndexedSwap m) k q r) (hm : m ≤ n) (p : ItBoard)
    (hp : RelBoard m f p q) :
    ∃ z : ItBoard, ItoTrace (itIndexedSwap n) k p z ∧ RelBoard m f z r ∧
      ∀ j > m, z j = p j := by
  induction h generalizing p with
  | refl q =>
    exact ⟨p,ItoTrace.refl _,hp,fun _ _ => rfl⟩
  | @step k q q' r hs ht ih =>
    obtain ⟨i,hi,him,rfl⟩ := hs
    let p' := itRightWave p i (i+1)
    have hrel : RelBoard m f p' (itRightWave q i (i+1)) :=
      RelBoard.step hp hi him
    obtain ⟨z,hz,hr,haway⟩ := ih p' hrel
    refine ⟨z,ItoTrace.step ⟨i,hi,by omega,rfl⟩ hz,hr,?_⟩
    intro j hj
    rw [haway j hj]
    exact itRightWave_away (by omega) (by omega)

def boardCards (n : ℕ) (p : ItBoard) : Multiset ℕ :=
    (Finset.range n).sum (fun i => ({(p (i+1)).1, (p (i+1)).2} : Multiset ℕ))

theorem boardCards_wave {n i : ℕ} {p : ItBoard} (hi : 1 ≤ i) (hn : i < n) :
    boardCards n (itRightWave p i (i+1)) = boardCards n p := by
  unfold boardCards
  have hi' : i-1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hn' : i ∈ (Finset.range n).erase (i-1) := Finset.mem_erase.mpr ⟨by omega,Finset.mem_range.mpr hn⟩
  rw [← Finset.sum_erase_add _ _ hi',← Finset.sum_erase_add _ _ hi']
  rw [← Finset.sum_erase_add _ _ hn',← Finset.sum_erase_add _ _ hn']
  have he :
      (∑ j ∈ ((Finset.range n).erase (i-1)).erase i,
          ({(itRightWave p i (i+1) (j+1)).1,(itRightWave p i (i+1) (j+1)).2} : Multiset ℕ)) =
        ∑ j ∈ ((Finset.range n).erase (i-1)).erase i,
          ({(p (j+1)).1,(p (j+1)).2} : Multiset ℕ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h₀ : j ≠ i := (Finset.mem_erase.mp hj).1
    have h₁ : j ≠ i-1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    rw [itRightWave_away (by omega) (by omega)]
  rw [he,show i-1+1=i by omega]
  have e₁ : itRightWave p i (i+1) i = ((p (i+1)).1,(p i).1) := by
    simp (disch := omega) [itRightWave]
  have e₂ : itRightWave p i (i+1) (i+1) = ((p (i+1)).2,(p i).2) := by
    simp (disch := omega) [itRightWave]
  rw [e₁,e₂]
  simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.add_cons]
  ext z
  simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
  omega
