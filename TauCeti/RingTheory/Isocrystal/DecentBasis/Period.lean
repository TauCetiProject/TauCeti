/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Isocrystal.DecentBasis.BlockSlopes
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Fiber
public import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Which periods recover an isocrystal from its decent fibre?

For Chen's fibre functor one fixes a period `r` for a whole category of isocrystals.
The period supplied by the definition of `LinearMap.HasNewtonSlopes` may be larger.
We use the cycles of the Dieudonné–Manin decomposition (`LinearMap.HasBlockSlopes`)
to compute the span of the period-`r` fibre. It is exactly the sum of the slope spaces
whose reduced denominators divide `r`.

For a pair of Frobenius-equivariant maps, `LinearMap.exact_decentFiberMap_iff` uses
naturality of scalar extension and faithfully flat descent to test exactness on the fibres.

In particular, when the coefficient field is the fixed field of the `r`-th power of
Frobenius, scalar extension recovers the original space if and only if all the denominators
divide `r`. For example, the block of slope `1 / 2` contributes nothing at odd periods.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.1 and Définition 3.3.1.
-/

public section

open Module

namespace LinearMap

variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V] {σ : L →+* L}
  {Φ : V →ₛₗ[σ] V} {π : L} {S : Multiset ℚ} {r : ℕ}

/-- A block decomposition gives a basis on which the denominator of each slope is already
a period for the corresponding vector. -/
theorem HasBlockSlopes.exists_basis_iterate_den (h : Φ.HasBlockSlopes π S) (hσπ : σ π = π) :
    ∃ e : Basis (Σ q : S, Fin (q : ℚ).den) L V, ∀ i,
      Φ^[(i.1 : ℚ).den] (e i) = π ^ (i.1 : ℚ).num • e i := by
  obtain ⟨e, he⟩ := hasBlockSlopes_iff.mp h
  exact ⟨e, fun ⟨q, j⟩ => TauCeti.iterate_apply_eq_smul_of_finRotate Φ
    (v := fun j => e ⟨q, j⟩) (by rw [map_zpow₀, hσπ]) (he q) j⟩

/-- If every block denominator divides `r`, there is a decent basis at this specified period.
The exponent on a block of slope `q` is `q.num * (r / q.den)`. -/
theorem HasBlockSlopes.exists_basis_iterate_of_den_dvd (h : Φ.HasBlockSlopes π S)
    (hσπ : σ π = π) (hd : ∀ q ∈ S, q.den ∣ r) :
    ∃ e : Basis (Σ q : S, Fin (q : ℚ).den) L V, ∀ i,
      Φ^[r] (e i) = π ^ ((i.1 : ℚ).num * (r / (i.1 : ℚ).den : ℕ) : ℤ) • e i := by
  obtain ⟨e, he⟩ := h.exists_basis_iterate_den hσπ
  refine ⟨e, fun i => ?_⟩
  have hi := iterate_mul_apply_eq_zpow_smul hσπ (he i) (r / (i.1 : ℚ).den)
  rwa [Nat.mul_div_cancel' (hd (i.1 : ℚ) (by simp))] at hi

variable (K : Type*) [CommRing K] [Algebra K L] [Module K V] [IsScalarTower K L V]

/-- Only slopes of denominator dividing the positive period can contribute to the decent
fibre, even without a block decomposition. -/
theorem span_decentFiber_le_iSup_slopeSpace (hr : r ≠ 0) :
    Submodule.span L (Φ.decentFiber K π r : Set V) ≤
      ⨆ q : ℚ, ⨆ (_ : q.den ∣ r), Φ.slopeSpace π q := by
  rw [decentFiber_def, Submodule.span_span_of_tower, Submodule.span_le]
  rintro x ⟨c, hc⟩
  have hd : ((c : ℚ) / r).den ∣ r :=
    (Rat.den_dvd_iff_exists_eq_intCast_div hr).2 ⟨c, rfl⟩
  exact Submodule.mem_iSup_of_mem ((c : ℚ) / r) <| Submodule.mem_iSup_of_mem hd
    (mem_slopeSpace_of_iterate_eq (Nat.pos_of_ne_zero hr) (by field_simp) hc)

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- The span over `L` of the decent fibre of a sum of blocks is precisely the sum of the
slope spaces with denominator dividing the period. -/
theorem HasBlockSlopes.span_decentFiber_eq_iSup_slopeSpace (h : Φ.HasBlockSlopes π S)
    (hσπ : σ π = π) (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1) :
    Submodule.span L (Φ.decentFiber K π r : Set V) =
      ⨆ q : ℚ, ⨆ (_ : q.den ∣ r), Φ.slopeSpace π q := by
  by_cases hr : r = 0
  · subst r
    have htop : Φ.decentFiber K π 0 = ⊤ := by
      refine eq_top_iff.mpr fun x _ => mem_decentFiber_of_iterate_eq (c := 0) ?_
      simp
    simp [htop, (h.hasNewtonSlopes hσπ).iSup_slopeSpace_eq_top]
  refine le_antisymm (span_decentFiber_le_iSup_slopeSpace K hr) (iSup₂_le fun q hq => ?_)
  obtain ⟨e, he⟩ := h.exists_basis_iterate_den hσπ
  rw [slopeSpace_eq_span_image hv hπ hvπ e (s := fun i => (i.1 : ℚ))
    (fun i => ⟨_, _, Rat.den_pos _, by rw [mul_comm, Rat.mul_den_eq_num], he i⟩),
    Submodule.span_le]
  rintro _ ⟨i, rfl : (i.1 : ℚ) = q, rfl⟩
  obtain ⟨m, rfl⟩ := hq
  exact Submodule.subset_span (mem_decentFiber_of_iterate_eq
    (iterate_mul_apply_eq_zpow_smul hσπ (he i) m))

variable {K}

/-- **Scalar extension at a prescribed period.** Suppose the fixed scalars of `σ ^ r` come
from `K`. The canonical map from `L ⊗[K] Φ.decentFiber K π r` to `V` is an isomorphism exactly
when every block slope has denominator dividing `r`. -/
theorem HasBlockSlopes.isBaseChange_decentFiber_subtype_iff (h : Φ.HasBlockSlopes π S)
    (hσπ : σ π = π) (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L)) :
    IsBaseChange L (Φ.decentFiber K π r).subtype ↔ ∀ q ∈ S, q.den ∣ r := by
  constructor
  · intro hb q hq
    by_contra hd
    have htop := hb.span_range_eq_top
    rw [← coe_range, Submodule.range_subtype, h.span_decentFiber_eq_iSup_slopeSpace K
      hσπ hv hπ hvπ] at htop
    have hdis := (iSupIndep_slopeSpace hv hπ hvπ Φ).disjoint_biSup
      (x := q) (y := {t : ℚ | t.den ∣ r}) hd
    simp only [Set.mem_ofPred_eq, htop, disjoint_top] at hdis
    obtain ⟨e, he⟩ := h.exists_basis_iterate_den hσπ
    let i : Σ t : S, Fin (t : ℚ).den := ⟨⟨q, ⟨0, Multiset.count_pos.mpr hq⟩⟩, ⟨0, q.den_pos⟩⟩
    have hi : e i ∈ Φ.slopeSpace π q :=
      mem_slopeSpace_of_iterate_eq q.den_pos (by rw [mul_comm, Rat.mul_den_eq_num]) (he i)
    exact e.ne_zero i (by simpa only [hdis, Submodule.mem_bot] using hi)
  · intro hd
    obtain ⟨e, he⟩ := h.exists_basis_iterate_of_den_dvd hσπ hd
    exact isBaseChange_decentFiber_subtype hv hπ hvπ hK
      (e := e) (a := fun i => (i.1 : ℚ).num * (r / (i.1 : ℚ).den : ℕ)) he

section Exact

variable {W U : Type*} [AddCommGroup W] [Module L W] [Module K W] [IsScalarTower K L W]
  [AddCommGroup U] [Module L U] [Module K U] [IsScalarTower K L U]
  {Ψ : W →ₛₗ[σ] W} {Θ : U →ₛₗ[σ] U}

/-- The scalar extension maps of decent fibres are natural in Frobenius-equivariant maps,
even at periods for which they are not isomorphisms. -/
theorem comp_liftBaseChange_decentFiber_subtype (f : V →ₗ[L] W)
    (hf : ∀ x, f (Φ x) = Ψ (f x)) :
    f.comp ((Φ.decentFiber K π r).subtype.liftBaseChange L) =
      ((Ψ.decentFiber K π r).subtype.liftBaseChange L).comp
        ((decentFiberMap K π r f hf).baseChange L) :=
  (liftBaseChange_comp_baseChange L (by ext; simp)).symm

/-- **Exactness of the decent fibre.** Over a faithfully flat coefficient extension,
if scalar extension recovers the three spaces, a pair of Frobenius-equivariant maps is
exact on the fibres if and only if it is exact on the original spaces. -/
theorem exact_decentFiberMap_iff [Module.FaithfullyFlat K L]
    (hV : IsBaseChange L (Φ.decentFiber K π r).subtype)
    (hW : IsBaseChange L (Ψ.decentFiber K π r).subtype)
    (hU : IsBaseChange L (Θ.decentFiber K π r).subtype)
    (f : V →ₗ[L] W) (g : W →ₗ[L] U)
    (hf : ∀ x, f (Φ x) = Ψ (f x)) (hg : ∀ x, g (Ψ x) = Θ (g x)) :
    Function.Exact (decentFiberMap K π r f hf) (decentFiberMap K π r g hg) ↔
      Function.Exact f g := by
  rw [← Module.FaithfullyFlat.lTensor_exact_iff_exact K L,
    ← baseChange_eq_lTensor, ← baseChange_eq_lTensor]
  exact exact_iff_of_surjective_of_bijective_of_injective _ _ f g _ _ _
    (comp_liftBaseChange_decentFiber_subtype f hf) (comp_liftBaseChange_decentFiber_subtype g hg)
    hV.liftBaseChange_bijective.surjective hW.liftBaseChange_bijective
    hU.liftBaseChange_bijective.injective

end Exact

end LinearMap
