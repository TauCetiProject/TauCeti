/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis.BlockSlopes
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Fiber
public import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Which periods recover an isocrystal from its decent fibre?

For Chen's fibre functor one fixes a period `r` for a whole category of isocrystals.
The period supplied by the definition of `LinearMap.HasNewtonSlopes` may be larger.
Suppose `σ` fixes `π ≠ 0` and preserves a valuation `v` with `v π ≠ 1`.
We use the cycles of the Dieudonné–Manin decomposition (`LinearMap.HasBlockSlopes`)
to compute the span of the period-`r` fibre. It is exactly the sum of the slope spaces
whose reduced denominators divide `r`.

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

/-- Suppose `σ` fixes `π ≠ 0` and preserves a valuation `v` with `v π ≠ 1`. The span over
`L` of the decent fibre of a sum of blocks is precisely the sum of the slope spaces with
denominator dividing the period. -/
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

/-- **Scalar extension at a prescribed period.** Suppose `σ` fixes `π ≠ 0` and preserves a
valuation `v` with `v π ≠ 1`. If the fixed scalars of `σ ^ r` come from `K`, the canonical
map from `L ⊗[K] Φ.decentFiber K π r` to `V` is an isomorphism exactly when every block
slope has denominator dividing `r`. -/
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
    let i : Σ t : S, Fin (t : ℚ).den :=
      ⟨S.mkToType q ⟨0, Multiset.count_pos.mpr hq⟩, ⟨0, Rat.den_pos _⟩⟩
    have hiq : (i.1 : ℚ) = q := Multiset.coe_mk
    have hei := he i
    rw [hiq] at hei
    have hi : e i ∈ Φ.slopeSpace π q :=
      mem_slopeSpace_of_iterate_eq q.den_pos (by rw [mul_comm, Rat.mul_den_eq_num]) hei
    exact e.ne_zero i (by simpa only [hdis, Submodule.mem_bot] using hi)
  · intro hd
    obtain ⟨e, he⟩ := h.exists_basis_iterate_of_den_dvd hσπ hd
    exact isBaseChange_decentFiber_subtype hv hπ hvπ hK
      (e := e) (a := fun i => (i.1 : ℚ).num * (r / (i.1 : ℚ).den : ℕ)) he

end LinearMap
