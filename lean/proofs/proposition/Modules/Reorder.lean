import Physical
import Lift

def samePair (x y : ℕ × ℕ) : Prop := x=y ∨ x=(y.2,y.1)

def sameBoard (n : ℕ) (p q : ItBoard) : Prop := ∀ i, 1 ≤ i → i ≤ n → samePair (p i) (q i)

inductive ItPath (n : ℕ) : ℕ → ItBoard → ItBoard → Prop
  | refl (p) : ItPath n 0 p p
  | swap {k p q z} : itIndexedSwap n p q → ItPath n k q z → ItPath n (k+1) p z
  | reorder {k p q z} : sameBoard n p q → ItPath n k q z → ItPath n k p z

theorem ItPath.trans {n k l p q z} (hp : ItPath n k p q) (hq : ItPath n l q z) :
    ItPath n (k+l) p z := by
  induction hp with
  | refl => simpa using hq
  | swap h _ ih => simpa only [Nat.succ_add] using ItPath.swap h (ih hq)
  | reorder h _ ih => exact ItPath.reorder h (ih hq)

theorem ItoTrace.toPath {n k p q} (h : ItoTrace (itIndexedSwap n) k p q) :
    ItPath n k p q := by
  induction h with
  | refl => exact ItPath.refl _
  | step h _ ih => exact ItPath.swap h ih

theorem sameBoard_physical {n p q} (hn : 0 < n) (h : sameBoard n p q) :
    cardsOf hn p = cardsOf hn q := by
  funext i
  have := i.isLt
  rcases h (i.val+1) (by omega) (by omega) with hp|hp
  · simp only [cardsOf,hp]
  · simp only [cardsOf,hp,Multiset.insert_eq_cons]
    exact Multiset.cons_swap _ _ _

theorem ItPath.physical {n k p q} (h : ItPath n k p q) (hn : 0 < n) :
    ∃ l ≤ k, PhysicalTrace n l (cardsOf hn p) (cardsOf hn q) := by
  induction h with
  | refl => exact ⟨0,by omega,PhysicalTrace.refl _⟩
  | swap h _ ih =>
    obtain ⟨l,hl,ht⟩ := ih
    rcases itIndexedSwap_physical hn h with he | hm
    · rw [he]; exact ⟨l,by omega,ht⟩
    · exact ⟨l+1,by omega,PhysicalTrace.step hm ht⟩
  | reorder h _ ih =>
    rw [sameBoard_physical hn h]
    exact ih

theorem sameBoard_cards {n p q} (h : sameBoard n p q) :
    boardCards n p = boardCards n q := by
  unfold boardCards
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rcases h (i+1) (by omega) (by omega) with hp|hp
  · simp only [hp]
  · simp only [hp,Multiset.insert_eq_cons]
    exact Multiset.cons_swap _ _ _

theorem RelBoard.reorder {n m : ℕ} {f : ℕ → ℕ} {p q r : ItBoard} (_hm : m ≤ n)
    (h : RelBoard m f p q) (hr : sameBoard m q r) :
    ∃ z : ItBoard, sameBoard n p z ∧ RelBoard m f z r ∧ ∀ j > m, z j=p j := by
  let z : ItBoard := fun j => if 1 ≤ j ∧ j ≤ m ∧ mapBoard f p j ≠ r j
    then ((p j).2,(p j).1) else p j
  refine ⟨z,?_,?_,?_⟩
  · intro i hi hin
    unfold z samePair
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro i hi him
    have he := h i hi him
    by_cases hh : mapBoard f p i = r i
    · have hz : z i = p i := ite_eq_right (fun h => h.2.2 hh)
      change (f (z i).1, f (z i).2) = r i
      rw [hz]
      exact hh
    · have hs := he.trans ((hr i hi him).resolve_left (fun h => hh (he.trans h)))
      change mapBoard f z i = r i
      unfold mapBoard z
      rw [ite_eq_left ⟨hi,him,hh⟩]
      change (f (p i).1,f (p i).2) = ((r i).2,(r i).1) at hs
      exact Prod.ext (congrArg Prod.snd hs) (congrArg Prod.fst hs)
  · intro j hj
    exact ite_eq_right (fun h => (Nat.not_le.mpr hj) h.2.1)

theorem ItPath.lift {n m : ℕ} {f : ℕ → ℕ} {k : ℕ} {q r : ItBoard}
    (h : ItPath m k q r) (hm : m ≤ n) (p : ItBoard)
    (hp : RelBoard m f p q) :
    ∃ z : ItBoard, ItPath n k p z ∧ RelBoard m f z r ∧
      (∀ j > m, z j = p j) ∧ boardCards m z = boardCards m p := by
  induction h generalizing p with
  | refl q => exact ⟨p,ItPath.refl _,hp,fun _ _ => rfl,rfl⟩
  | @swap k q q' r hs ht ih =>
    obtain ⟨i,hi,him,rfl⟩ := hs
    let p' := itRightWave p i (i+1)
    have hrel : RelBoard m f p' (itRightWave q i (i+1)) :=
      RelBoard.step hp hi him
    obtain ⟨z,hz,hr,haway,hc⟩ := ih p' hrel
    refine ⟨z,ItPath.swap ⟨i,hi,by omega,rfl⟩ hz,hr,?_,?_⟩
    · intro j hj
      rw [haway j hj]
      exact itRightWave_away (by omega) (by omega)
    · rw [hc,boardCards_wave hi him]
  | @reorder k q q' r hs ht ih =>
    obtain ⟨p',hp',hrel,haway⟩ := RelBoard.reorder hm hp hs
    obtain ⟨z,hz,hr,haway',hc⟩ := ih p' hrel
    refine ⟨z,ItPath.reorder hp' hz,hr,?_,?_⟩
    · intro j hj
      rw [haway' j hj,haway j hj]
    · rw [hc,sameBoard_cards (n := m) (p := p) (q := p')
        (fun j hj hjm => hp' j hj (by omega)) |>.symm]
