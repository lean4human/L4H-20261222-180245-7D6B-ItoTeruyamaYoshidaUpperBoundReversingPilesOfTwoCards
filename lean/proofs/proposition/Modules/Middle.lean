import Tags

def framedBoard (m : ℕ) (f : ℕ → ℕ) (p base : ItBoard) : ItBoard :=
  fun i => if i ≤ m then mapBoard f p i else base i

theorem ItPath.mapFramed {n m k : ℕ} {p q : ItBoard} (h : ItPath m k p q)
    (hm : m ≤ n) (f : ℕ → ℕ) (base : ItBoard) :
    ItPath n k (framedBoard m f p base) (framedBoard m f q base) := by
  induction h with
  | refl => exact ItPath.refl _
  | swap hs _ ih => exact ItPath.swap (itIndexedSwap_map hm hs base f) ih
  | reorder hr _ ih =>
    apply ItPath.reorder _ ih
    intro i hi hn
    by_cases him : i ≤ m
    · rcases hr i hi him with hEq|hEq
      · exact Or.inl (by simp [framedBoard,mapBoard,him,hEq])
      · exact Or.inr (by simp [framedBoard,mapBoard,him,hEq])
    · exact Or.inl (by simp [framedBoard,him])

theorem ItPath.changeEndpoints {n k : ℕ} {a b p q : ItBoard} (h : ItPath n k p q)
    (ha : sameBoard n a p) (hb : sameBoard n q b) : ItPath n k a b := by
  have ht := h.trans (ItPath.reorder hb (ItPath.refl b))
  exact ItPath.reorder ha (by simpa only [Nat.add_zero] using ht)

theorem tagPath {m k : ℕ} {p q : ItBoard} (h : ItPath m k q itGoal)
    (hp : RelBoard m tagLabel p q) (hn : (boardCards m p).Nodup) :
    ItPath m k p (fun j => (2*j,2*j+1)) := by
  obtain ⟨r,hr,hrel,_,hcards⟩ := h.lift (n := m) le_rfl p hp
  have hh : (boardCards m r).Nodup := hcards ▸ hn
  exact hr.changeEndpoints (fun _ _ _ => Or.inl rfl) (tagFinish_pair hrel hh)

def oddTag (m x : ℕ) : ℕ :=
  if x = 2*m then 2*m-1
  else if x = 2*m+1 then m
  else if x%2=0 then x else x-2

theorem taggedFirstWave_rel (m : ℕ) (hm : 1 ≤ m) :
    RelBoard m tagLabel (itRightWave (tagStart m) 1 m) (itRightWave (itStart m) 1 m) := by
  intro i hi him
  rw [mapBoard_wave]
  unfold itRightWave
  by_cases he : 1 = m
  · simpa only [he,ite_true] using tagStart_rel m i hi him
  · by_cases h1 : i=1
    · subst i
      simp (disch := omega) only [ite_eq_right]
      rw [tagStart_rel m 2 (by omega) (by omega),tagStart_rel m 1 (by omega) (by omega)]
    · by_cases h2 : i=m
      · subst i
        simp (disch := omega) only [ite_eq_right]
        rw [tagStart_rel m m (by omega) (by omega),tagStart_rel m 1 (by omega) (by omega)]
      · simp (disch := omega) only [ite_eq_left,ite_eq_right]
        rw [tagStart_rel m (i+1) (by omega) (by omega),tagStart_rel m i hi him]

theorem boardCards_trace {n k : ℕ} {p q : ItBoard} (h : ItoTrace (itIndexedSwap n) k p q) :
    boardCards n q = boardCards n p := by
  induction h with
  | refl => rfl
  | step hs _ ih =>
    obtain ⟨i,hi,hn,rfl⟩ := hs
    exact ih.trans (boardCards_wave hi hn)

theorem taggedFirstWave_nodup (m : ℕ) (hm : 1 ≤ m) :
    (boardCards m (itRightWave (tagStart m) 1 m)).Nodup := by
  rw [boardCards_trace (itWave_trace (n := m) (by omega) le_rfl hm)]
  exact tagStart_nodup m

theorem evenMiddle {m k : ℕ} (hm : 1 ≤ m)
    (h : ItPath m k (itStart m) itGoal) :
    ItPath (2*m) k (firstSweepBoard (2*m) m) (lastSweepBoard (2*m)) := by
  have ht := tagPath h (tagStart_rel m) (tagStart_nodup m)
  let base := firstSweepBoard (2*m) m
  have hframe := ht.mapFramed (show m ≤ 2*m by omega) (fun i => i-1) base
  apply hframe.changeEndpoints
  · intro i hi hin
    apply Or.inl
    by_cases him : i ≤ m
    · simp (disch := omega) only [framedBoard,base,mapBoard,tagStart,firstSweepBoard,
        ite_eq_left]
      exact Prod.ext (by omega) (by omega)
    · simp (disch := omega) only [framedBoard,base,ite_eq_right]
  · intro i hi hin
    apply Or.inl
    by_cases him : i ≤ m
    · simp (disch := omega) only [framedBoard,mapBoard,lastSweepBoard,
        ite_eq_left]
      exact Prod.ext (by omega) (by omega)
    · simp (disch := omega) only [framedBoard,base,mapBoard,lastSweepBoard,firstSweepBoard,
        ite_eq_left,ite_eq_right]

theorem oddTag_even {m i : ℕ} (_hi : 1 ≤ i) (him : i < m) :
    oddTag m (2*i) = 2*i := by
  unfold oddTag
  simp (disch := omega) only [ite_eq_left,ite_eq_right]

theorem oddTag_odd {m i : ℕ} (hi : 1 ≤ i) (him : i < m) :
    oddTag m (2*i+1) = 2*i-1 := by
  unfold oddTag
  simp (disch := omega) only [ite_eq_right]
  omega

theorem oddTag_top_even (m : ℕ) : oddTag m (2*m) = 2*m-1 := by
  simp [oddTag]

theorem oddTag_top_odd (m : ℕ) : oddTag m (2*m+1) = m := by
  simp (disch := omega) [oddTag]

theorem oddStart_middle {m : ℕ} (hm : 2 ≤ m) :
    sameBoard (2*m-1) (firstSweepBoard (2*m-1) (m-1))
      (framedBoard m (oddTag m) (itRightWave (tagStart m) 1 m) (firstSweepBoard (2*m-1) (m-1))) := by
  intro i hi hn
  apply Or.inl
  by_cases h : i ≤ m
  · unfold framedBoard mapBoard
    rw [ite_eq_left h]
    by_cases h₁ : i=1
    · subst i
      simp (disch := omega) only [itRightWave,tagStart,firstSweepBoard,
        ite_eq_left,ite_eq_right,ite_true]
      have he : m+1-1=m := by omega
      have he' : m+1-(1+1)=m-1 := by omega
      simp only [he,he']
      rw [oddTag_even (by omega) (by omega),oddTag_top_even]
      exact Prod.ext (by omega) (by omega)
    by_cases h₂ : i=m
    · subst i
      simp (disch := omega) only [itRightWave,tagStart,firstSweepBoard,ite_eq_left,ite_eq_right,ite_true]
      rw [show m+1-m=1 by omega,show m+1-1=m by omega,oddTag_top_odd,oddTag_odd (by omega) (by omega)]
      exact Prod.ext (by omega) (by omega)
    · simp (disch := omega) only [itRightWave,tagStart,firstSweepBoard,ite_eq_left,ite_eq_right]
      rw [oddTag_even (by omega) (by omega),oddTag_odd (by omega) (by omega)]
      exact Prod.ext (by omega) (by omega)
  · exact (ite_eq_right h).symm

theorem oddEnd_middle {m : ℕ} (hm : 2 ≤ m) :
    sameBoard (2*m-1) (framedBoard m (oddTag m) (fun j => (2*j,2*j+1))
      (firstSweepBoard (2*m-1) (m-1))) (lastSweepBoard (2*m-1)) := by
  intro i hi hin
  by_cases h : i ≤ m
  · unfold framedBoard mapBoard
    rw [ite_eq_left h]
    right
    by_cases he : i=m
    · subst i
      simp (disch := omega) only [lastSweepBoard,ite_eq_left,ite_eq_right,
        oddTag_top_even,oddTag_top_odd]
    · simp (disch := omega) only [lastSweepBoard,ite_eq_left]
      rw [oddTag_even hi (by omega),oddTag_odd hi (by omega)]
  · left
    simp (disch := omega) only [framedBoard,firstSweepBoard,lastSweepBoard,ite_eq_left,ite_eq_right]

theorem oddMiddle {m k : ℕ} (hm : 2 ≤ m)
    (h : ItPath m k (itRightWave (itStart m) 1 m) itGoal) :
    ItPath (2*m-1) k (firstSweepBoard (2*m-1) (m-1)) (lastSweepBoard (2*m-1)) := by
  have ht := tagPath h (taggedFirstWave_rel m (by omega)) (taggedFirstWave_nodup m (by omega))
  have hframe := ht.mapFramed (show m ≤ 2*m-1 by omega) (oddTag m)
    (firstSweepBoard (2*m-1) (m-1))
  exact hframe.changeEndpoints (oddStart_middle hm) (oddEnd_middle hm)
