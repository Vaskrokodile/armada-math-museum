import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2.H3 := by
  intro A B hAB hcard
  have hle : A.card ≤ B.card := Finset.card_le_card hAB
  have hsdiff : (B \ A).card + A.card = B.card := Finset.card_sdiff_add_card_eq_card hAB
  omega
