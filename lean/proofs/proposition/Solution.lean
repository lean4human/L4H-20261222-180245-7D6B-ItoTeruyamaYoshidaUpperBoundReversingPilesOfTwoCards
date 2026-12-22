import Target
import Assemble

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have hpos : 0 < n := by omega
  obtain ⟨k,hk,hl,ht⟩ := itoConstruction n hpos
  have hf := fullPath_from_tail hpos hk ht
  obtain ⟨l,hlk,hmoves⟩ := hf.physical hpos
  rw [cardsOf_start,cardsOf_goal] at hmoves
  exact ⟨l,by omega,hmoves.witness⟩
