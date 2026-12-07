import OMAStatements.S_mo_370007
import Mathlib

open OMA.S_mo_370007

namespace OMAProof370007

noncomputable def phi {A B : Space} (f : Map A B) : Free A →ₗ[ℝ] Free B :=
  Finsupp.linearCombination ℝ (fun g : Gen A => (gen (push f g.1) g.2 : Free B))

lemma phi_gen {A B : Space} (f : Map A B) (p : Plot A) (v : E p.D.n) :
    phi f (gen p v) = gen (push f p) v := by
  simp only [phi, gen, Finsupp.linearCombination_single, one_smul]

lemma push_ident {A : Space} (p : Plot A) : push (ident A) p = p := rfl

lemma push_comp {A B C : Space} (g : Map B C) (f : Map A B) (p : Plot A) :
    push (comp g f) p = push g (push f p) := rfl

lemma phi_ident {A : Space} : phi (ident A) = LinearMap.id := by
  refine Finsupp.lhom_ext (fun i c => ?_)
  simp only [phi, Finsupp.linearCombination_single, LinearMap.id_apply, push_ident, gen]
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

lemma phi_comp {A B C : Space} (g : Map B C) (f : Map A B) :
    phi (comp g f) = (phi g).comp (phi f) := by
  refine Finsupp.lhom_ext (fun i c => ?_)
  simp only [phi, LinearMap.comp_apply, Finsupp.linearCombination_single, gen]
  rw [LinearMap.map_smul, Finsupp.linearCombination_single, one_smul]
  rfl

lemma phi_le {A B : Space} (f : Map A B) :
    relations A ≤ Submodule.comap (phi f) (relations B) := by
  rw [relations, Submodule.span_le]
  rintro v hv
  induction hv with
  | add p v w =>
      have h : gen (push f p) (v + w) - gen (push f p) v - gen (push f p) w ∈ relations B :=
        Submodule.subset_span (Rel.add (push f p) v w)
      have h2 : phi f (gen p (v + w) - gen p v - gen p w) =
          gen (push f p) (v + w) - gen (push f p) v - gen (push f p) w := by
        rw [map_sub, map_sub, phi_gen, phi_gen, phi_gen]
      change phi f (gen p (v + w) - gen p v - gen p w) ∈ relations B
      rw [h2]
      exact h
  | scale p r v =>
      have h : gen (push f p) (r • v) - r • gen (push f p) v ∈ relations B :=
        Submodule.subset_span (Rel.scale (push f p) r v)
      have h2 : phi f (gen p (r • v) - r • gen p v) =
          gen (push f p) (r • v) - r • gen (push f p) v := by
        rw [map_sub, map_smul, phi_gen, phi_gen]
      change phi f (gen p (r • v) - r • gen p v) ∈ relations B
      rw [h2]
      exact h
  | change p q h sm hz maps triangle v =>
      have hrel : gen (push f p) v - gen (push f q) (fderiv ℝ h 0 v) ∈ relations B := by
        refine Submodule.subset_span (Rel.change (push f p) (push f q) h sm hz maps ?_ v)
        intro z
        exact congrArg f.f (triangle z)
      have h2 : phi f (gen p v - gen q (fderiv ℝ h 0 v)) =
          gen (push f p) v - gen (push f q) (fderiv ℝ h 0 v) := by
        rw [map_sub, phi_gen, phi_gen]
      change phi f (gen p v - gen q (fderiv ℝ h 0 v)) ∈ relations B
      rw [h2]
      exact hrel

noncomputable def dmap {A B : Space} (f : Map A B) : Tangent A →ₗ[ℝ] Tangent B :=
  (relations A).liftQ ((relations B).mkQ ∘ₗ phi f) (by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    exact phi_le f)

lemma extQ {A C : Space} (u v : Tangent A →ₗ[ℝ] Tangent C)
    (h : ∀ y : Free A, u ((relations A).mkQ y) = v ((relations A).mkQ y)) : u = v := by
  refine LinearMap.ext (fun x => ?_)
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (relations A) x
  exact h y

end OMAProof370007

open OMAProof370007

theorem OMA.solution : type_of% @OMA.S_mo_370007.main := by
  let D : (A B : Space) → Map A B → Tangent A →ₗ[ℝ] Tangent B := fun A B f => dmap f
  refine ⟨D, ?_, ?_, ?_⟩
  · intro A B f p v
    simp only [D]
    simp only [dmap, inc]
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
    simp only [LinearMap.comp_apply, phi_gen]
  · intro A
    simp only [D]
    apply extQ
    intro y
    simp only [dmap]
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    exact congrArg (relations A).mkQ (LinearMap.congr_fun phi_ident y)
  · intro A B C f g
    simp only [D]
    apply extQ
    intro y
    simp only [dmap, LinearMap.comp_apply]
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
    exact congrArg (relations C).mkQ (LinearMap.congr_fun (phi_comp (g := g) (f := f)) y)
