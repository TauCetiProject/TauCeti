/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import TauCeti.RingTheory.Prismatic.Transversal
import TauCeti.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.CompleteFiltration
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.Ideal.Dual
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# A transversal prism is complete for the ideals `I_r`

Let `(A, I)` be a transversal prism and `I_r = I · φ(I) A ⋯ φ^(r - 1)(I) A`
(`TauCeti.Prismatic.BKTwist.Ir`). Following Bhatt and Lurie (§2.2), `A` is the inverse limit of
the quotients `A / I_r`, and also of the quotients `A / φ(I_r) A`: the decreasing filtrations
`r ↦ I_r` and `r ↦ φ(I_r) A` of `A` are complete and separated
(`TauCeti.IsCompleteFiltration`). These are the inverse systems along which the Breuil–Kisin twist
`A{1} = lim_r I_r / I_r ^ 2` is built, and, through `φ^* I_r ≃ I⁻¹ I_(r + 1)`, its Frobenius.

These topologies are finer than the `(p, I)`-adic one, as `I_r ⊆ (p, I) ^ r`. They differ from it
unless `A = 0`: `p` is not topologically nilpotent for them, as `A / I_r` has no `p`-torsion. Both
results apply the completeness criterion
`TauCeti.IsDerivedComplete.isCompleteFiltration_of_le_pow` for `J = (p, I)` and `g = p`. Its main
input is that, modulo `p`, the ideals `I_r` cut out a separated filtration: `⋂_r (I_r + (p)) = (p)`
(`TauCeti.Prism.IsTransversal.iInf_Ir_sup_span_natCast`). An element `x` of this intersection
is, modulo `p`, a combination `∑ aᵢ fᵢ(y)` with `aᵢ ∈ I`, `fᵢ : I → A` and `y ∈ I_(r + 1)`
congruent to `x`; since `I_(r + 1) = I · φ(I_r) A` and `φ(I_r) A ⊆ I_r + (p)`, the `fᵢ(y)` lie in
the intersection again. So the intersection is `I` times itself modulo `p`, and it vanishes by
derived Nakayama, because `A / p` is derived `I`-complete. Transversality makes `fᵢ(y)`
independent of `r` modulo `p`.

## Main results

* `TauCeti.Prism.IsTransversal.iInf_Ir_sup_span_natCast`: `⋂_r (I_r + (p)) = (p)`.
* `TauCeti.Prism.IsTransversal.isCompleteFiltration_Ir`: `A = lim_r A / I_r`.
* `TauCeti.Prism.IsTransversal.isCompleteFiltration_map_Ir`: `A = lim_r A / φ(I_r) A`.

## References

* B. Bhatt and J. Lurie, *Absolute prismatic cohomology*, arXiv:2201.06120, §2.2 and
  Construction 2.2.14.
-/

public section

namespace TauCeti.Prism.IsTransversal

open Ideal DeltaRing Prismatic.BKTwist

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [DeltaRing p B] {P : Prism p B}

variable (hP : P.IsTransversal)
include hP

/-- Modulo `p`, the intersection `K = ⋂_r (I_r + (p))` of a transversal prism is `I K`. Write an
element of `K` as `y_r + (p)` with `y_r ∈ I_(r + 1) = I · φ(I_r) B`; for a functional `f` on `I`,
`f(y_r) ∈ φ(I_r) B ⊆ I_r + (p)`, and `f(y_0) ≡ f(y_r)` modulo `p` by transversality. As `I` is
projective, `y_0 ∈ K I` (`Module.forall_dual_apply_mem_iff`). -/
private theorem iInf_Ir_sup_span_le :
    ⨅ r, (Ir (frobenius p B) P.ideal r ⊔ span {(p : B)}) ≤
      P.ideal * (⨅ r, (Ir (frobenius p B) P.ideal r ⊔ span {(p : B)})) ⊔ span {(p : B)} := by
  intro y hy
  rw [Submodule.mem_iInf] at hy
  choose y' hy' z hz hyz using fun r => Submodule.mem_sup.mp (hy (r + 1))
  have hyI (r : ℕ) : y' r ∈ P.ideal := Ir_le _ _ r.succ_pos (hy' r)
  -- `y' 0 - y' r = p c` with `c ∈ I`, by transversality.
  have hc (r : ℕ) : ∃ c ∈ P.ideal, y' 0 - y' r = p * c := by
    obtain ⟨c₀, hc₀⟩ := mem_span_singleton'.mp (hz 0)
    obtain ⟨c, hc⟩ := mem_span_singleton'.mp (hz r)
    have hdiff : y' 0 - y' r = p * (c - c₀) := by linear_combination hyz 0 - hyz r + hc₀ - hc
    have hreg : IsLeftRegular (Ideal.Quotient.mk P.ideal (p : B)) := by
      rw [map_natCast]
      exact P.isTransversal_iff.mp hP
    exact ⟨c - c₀, Ideal.Quotient.isLeftRegular_mk_iff.mp hreg _
      (hdiff ▸ sub_mem (hyI 0) (hyI r)), hdiff⟩
  -- For a functional `f` on `I`, `f (y' 0)` lies in the intersection.
  have hf (f : Module.Dual B P.ideal) :
      f ⟨y' 0, hyI 0⟩ ∈ ⨅ r, (Ir (frobenius p B) P.ideal r ⊔ span {(p : B)}) := by
    refine Submodule.mem_iInf _ |>.mpr fun r => ?_
    obtain ⟨c, hcI, hcr⟩ := hc r
    have hsplit : (⟨y' 0, hyI 0⟩ : P.ideal) = ⟨y' r, hyI r⟩ + (p : B) • ⟨c, hcI⟩ :=
      Subtype.ext (by
        simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
        linear_combination hcr)
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    refine add_mem ?_ (mem_sup_right (mul_mem_right _ _ (mem_span_singleton_self _)))
    have hmul : y' r ∈ P.ideal * (Ir (frobenius p B) P.ideal r).map (frobenius p B) :=
      Ir_succ' (frobenius p B) P.ideal r ▸ hy' r
    exact (isFrobeniusLift_frobenius p B).map_le_sup_span_natCast _
      (P.ideal.apply_mem_of_mem_mul f hmul)
  -- Every functional takes `y' 0` into the intersection, so `y' 0` lies in `I` times it.
  have hmem := (Module.forall_dual_apply_mem_iff _ (⟨y' 0, hyI 0⟩ : P.ideal)).mp hf
  rw [Submodule.mem_smul_top_iff, smul_eq_mul, mul_comm] at hmem
  rw [← hyz 0]
  exact add_mem (mem_sup_left hmem) (mem_sup_right (hz 0))

/-- **`B ⧸ p` is separated for the ideals `I_r`.** For a transversal prism `(B, I)`,
`⋂_r (I_r + (p)) = (p)`. -/
theorem iInf_Ir_sup_span_natCast :
    ⨅ r, (Ir (frobenius p B) P.ideal r ⊔ span {(p : B)}) = span {(p : B)} := by
  set K := ⨅ r, (Ir (frobenius p B) P.ideal r ⊔ span {(p : B)})
  refine le_antisymm (fun x hx => ?_) (le_iInf fun r => le_sup_right)
  -- The image of `K` in `B ⧸ (p)` lies in the kernel of the map to `∏_r B ⧸ (I_r + (p))`, which
  -- is derived `I`-complete and equal to `I` times itself; it vanishes by derived Nakayama.
  let g : (B ⧸ span {(p : B)}) →ₗ[B] ∀ r : ℕ, B ⧸ (Ir (frobenius p B) P.ideal r ⊔ span {(p : B)}) :=
    LinearMap.pi fun r => Submodule.factor le_sup_right
  have hmem (y : B) : Submodule.Quotient.mk y ∈ LinearMap.ker g ↔ y ∈ K := by
    simp [g, K, funext_iff, Submodule.mem_iInf, Ideal.Quotient.eq_zero_iff_mem]
  have hI : IsDerivedComplete P.ideal B := P.isDerivedComplete.of_le le_sup_right
  have hK : IsDerivedComplete P.ideal (LinearMap.ker g) :=
    (hI.quotient_of_fg hI (Submodule.fg_span_singleton _)).ker (IsDerivedComplete.pi fun r =>
      hI.quotient_of_fg hI (Submodule.FG.sup (fg_Ir _ (P.fg_ideal) r)
        (Submodule.fg_span_singleton _))) g
  have hle : LinearMap.ker g ≤ P.ideal • LinearMap.ker g := by
    intro z hz
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ z
    have h := Submodule.mem_map_of_mem (f := (span {(p : B)}).mkQ)
      (iInf_Ir_sup_span_le hP ((hmem y).mp hz))
    rw [Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq, ← Ideal.smul_eq_mul,
      Submodule.map_smul''] at h
    have hKg : Submodule.map (span {(p : B)}).mkQ K ≤ LinearMap.ker g := by
      rintro _ ⟨y, hy, rfl⟩
      exact (hmem y).mpr hy
    exact Submodule.smul_mono le_rfl hKg h
  have hbot : LinearMap.ker g = ⊥ := by
    have : Subsingleton (LinearMap.ker g) := hK.subsingleton_of_smul_top_eq_top (P.fg_ideal) <|
      Submodule.map_injective_of_injective (LinearMap.ker g).injective_subtype <| by
        rw [Submodule.map_smul'', Submodule.map_subtype_top]
        exact le_antisymm Submodule.smul_le_right hle
    exact Submodule.eq_bot_of_subsingleton
  have hx' := (hmem x).mpr hx
  rwa [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hx'

/-- **A transversal prism is complete for the ideals `I_r`.** For a transversal prism `(B, I)`,
the filtration `r ↦ I_r` of `B` is complete and separated, so that `B = lim_r B / I_r` (Bhatt and
Lurie, §2.2). -/
theorem isCompleteFiltration_Ir : IsCompleteFiltration (Ir (frobenius p B) P.ideal) := by
  have hφ := isFrobeniusLift_frobenius p B
  refine P.isDerivedComplete.isCompleteFiltration_of_le_pow
    ((Submodule.fg_span_singleton _).sup P.fg_ideal) (mem_sup_left (mem_span_singleton_self _))
    hP.isLeftRegular_natCast (Ir_antitone _ _) (fg_Ir _ P.fg_ideal) (Ir_le_span_sup_pow _ hφ)
    (fun r => sup_le (le_sup_right.trans le_radical) (le_radical_Ir_sup_span _ hφ r))
    (fun r => ?_) hP.iInf_Ir_sup_span_natCast
  rw [map_natCast]
  exact hP.isLeftRegular_natCast_quotient_Ir r

/-- **A transversal prism is complete for the ideals `φ(I_r) B`.** For a transversal prism
`(B, I)`, the filtration `r ↦ φ(I_r) B` of `B` is complete and separated, so that
`B = lim_r B / φ(I_r) B` (Bhatt and Lurie, §2.2). -/
theorem isCompleteFiltration_map_Ir :
    IsCompleteFiltration fun r => (Ir (frobenius p B) P.ideal r).map (frobenius p B) := by
  have hφ := isFrobeniusLift_frobenius p B
  -- `φ` preserves `(p, I)`, and `φ(I_r) B ⊆ I_r + (p)`.
  have hJ : (span {(p : B)} ⊔ P.ideal).map (frobenius p B) ≤ span {(p : B)} ⊔ P.ideal :=
    (hφ.map_le_sup_span_natCast _).trans (sup_le le_rfl le_sup_left)
  refine P.isDerivedComplete.isCompleteFiltration_of_le_pow
    ((Submodule.fg_span_singleton _).sup P.fg_ideal) (mem_sup_left (mem_span_singleton_self _))
    hP.isLeftRegular_natCast (fun _ _ h => map_mono (Ir_antitone _ _ h))
    (fun r => (fg_Ir _ P.fg_ideal r).map _)
    (fun r => (map_mono (Ir_le_span_sup_pow _ hφ r)).trans ?_) (fun r => ?_) (fun r => ?_)
    (le_antisymm ((iInf_mono fun r => sup_le (hφ.map_le_sup_span_natCast _) le_sup_right).trans_eq
      hP.iInf_Ir_sup_span_natCast) (le_iInf fun _ => le_sup_right))
  · rw [Ideal.map_pow]
    exact pow_le_pow_left hJ r
  · -- `I_r` lies in the radical of `φ(I_r) B + (p)`, since `u ^ p ≡ φ(u)` modulo `p`.
    refine (sup_le (le_sup_right.trans le_radical) (le_radical_Ir_sup_span _ hφ r)).trans
      (radical_le_radical_iff.mpr (sup_le (fun u hu => ⟨p, ?_⟩) (le_sup_right.trans le_radical)))
    have h := mem_map_of_mem (frobenius p B) hu
    rw [frobenius_apply] at h
    simpa using sub_mem (mem_sup_left h) (mem_sup_right (mul_mem_right _ _
      (mem_span_singleton_self _)) : (p : B) * delta p u ∈ _ ⊔ span {(p : B)})
  · rw [map_natCast]
    exact hP.isLeftRegular_natCast_quotient_map_Ir r

end TauCeti.Prism.IsTransversal
