import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R1
open EuclideanGeometry
lemma cc (c : ℝ) (S : Set ℝ²) (h : ∀ p ∈ S, p 0 = c) : Collinear ℝ S := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 0 c, EuclideanSpace.single 1 1, fun p hp => ⟨p 1, ?_⟩⟩
  ext i
  fin_cases i
  · simp [h p hp]
  · simp
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R1.H1 := by
  intro c S h
  exact cc c S h
