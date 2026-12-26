/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Projection
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.PGroupInvariants
import TauCeti.RingTheory.Idempotents.Jacobson

/-!
# The Brauer projection at a normal `p`-subgroup

Let `k` be a field of characteristic `p`, `G` a finite group and `Q` a normal `p`-subgroup of
`G`. A nonzero idempotent of `k[G]` fixed by conjugation by `Q` has nonzero Brauer projection at
`Q`. This is the step of Webb, Corollary 12.3.4, pp. 236–237, that does not involve blocks.

* `Q` acts trivially on every irreducible representation `ρ` of `G`
  (`Representation.IsIrreducible.comp_eq_trivial_of_isPGroup`). So for `z ∈ k[G]` fixed by
  conjugation by `Q`, `ρ(z) = ∑_g z_g ρ(g)` is a sum of a function constant on the orbits of `Q`
  acting on `G` by conjugation; the orbits have `p`-power size, and the sum is the sum over the
  fixed points `C_G(Q)`. If `Br_Q(z) = 0`, the coefficients of `z` vanish there and `ρ(z) = 0`
  (`TauCeti.asAlgebraHom_eq_zero_of_brauerProjection_eq_zero`).
* An idempotent `e` of `k[G]` acting as `0` on every simple module lies in every maximal left
  ideal, hence in the Jacobson radical, and so is `0` (`IsIdempotentElem.eq_zero_of_mem_jacobson`).
  Thus a nonzero `Q`-invariant idempotent `e` has `Br_Q(e) ≠ 0`
  (`TauCeti.brauerProjection_ne_zero_of_isPGroup_of_normal`).

## Main results

* `TauCeti.asAlgebraHom_eq_zero_of_brauerProjection_eq_zero`: an element of `k[G]^Q` with
  `Br_Q(z) = 0` acts as `0` on every irreducible representation.
* `TauCeti.brauerProjection_ne_zero_of_isPGroup_of_normal`: a nonzero idempotent of `k[G]^Q` has
  nonzero Brauer projection at `Q`.
* `TauCeti.eq_of_commute_of_brauerProjection_eq`: commuting idempotents of `k[G]^Q` with the same
  Brauer projection at `Q` are equal.
* `TauCeti.coeff_eq_zero_of_notMem_centralizer_of_isPGroup`: the coefficients of a central
  idempotent of `k[G]` vanish outside `C_G(Q)`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Corollary 12.3.4, pp. 236–237.
-/

public section

namespace TauCeti

open MonoidAlgebra

variable {k G : Type*} [Field k] [Group G] [Finite G] {p : ℕ} [Fact p.Prime] [CharP k p]
  {Q : Subgroup G} [Q.Normal]

/-- **An element with vanishing Brauer projection at a normal `p`-subgroup acts as zero on every
irreducible representation.** Let `Q` be a normal `p`-subgroup of a finite group `G` and `k` a
field of characteristic `p`. If `z ∈ k[G]` is fixed by conjugation by `Q` and `Br_Q(z) = 0`, then
`z` acts as `0` on every irreducible representation of `G`. -/
theorem asAlgebraHom_eq_zero_of_brauerProjection_eq_zero (hQ : IsPGroup p Q)
    {V : Type*} [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    (hρ : Representation.IsIrreducible ρ)
    {z : MonoidAlgebra k G} (hz : z ∈ conjInvariants k Q) (hBr : brauerProjection Q z = 0) :
    ρ.asAlgebraHom z = 0 := by
  classical
  have := Fintype.ofFinite G
  have htriv := hρ.comp_eq_trivial_of_isPGroup p Q hQ
  have hq (g : G) (hg : g ∈ Q) : ρ g = 1 := by
    ext v
    simpa [Representation.trivial_apply] using congrArg (fun σ => σ ⟨g, hg⟩ v) htriv
  rw [ρ.asAlgebraHom_eq_sum z,
    IsPGroup.sum_eq_sum_centralizer_of_nsmul_eq_zero hQ (fun x => ?_) _ fun q hqQ a => ?_]
  · refine Finset.sum_eq_zero fun g hg => ?_
    rw [(brauerProjection_eq_zero_iff.1 hBr) g (Finset.mem_filter.1 hg).2, zero_smul]
  · rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  · simp [(mem_conjInvariants_iff_coeff.1 hz) q hqQ a, hq q hqQ, hq q⁻¹ (Q.inv_mem hqQ)]

/-- **A nonzero idempotent fixed by a normal `p`-subgroup has nonzero Brauer projection there.**
Let `Q` be a normal `p`-subgroup of a finite group `G` and `k` a field of characteristic `p`.
If `e ∈ k[G]^Q` is a nonzero idempotent, then `Br_Q(e) ≠ 0`. -/
theorem brauerProjection_ne_zero_of_isPGroup_of_normal (hQ : IsPGroup p Q)
    {e : MonoidAlgebra k G} (he : e ∈ conjInvariants k Q) (hidem : IsIdempotentElem e)
    (hne : e ≠ 0) : brauerProjection Q e ≠ 0 := by
  intro hBr
  -- `e` lies in every maximal left ideal `m`: it acts as `0` on the simple module `k[G] ⧸ m`.
  have hmem (m : Ideal (MonoidAlgebra k G)) (hm : m.IsMaximal) : e ∈ m := by
    have : IsSimpleModule (MonoidAlgebra k G) (MonoidAlgebra k G ⧸ m) :=
      isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 hm)
    have hρ := (Representation.isIrreducible_ofModule'_iff
      (k := k) (G := G) (MonoidAlgebra k G ⧸ m)).2 this
    have h0 := congrArg (fun f => f (Submodule.Quotient.mk 1))
      (asAlgebraHom_eq_zero_of_brauerProjection_eq_zero hQ hρ he hBr)
    simp only [Representation.asAlgebraHom_ofModule'_apply, LinearMap.zero_apply,
      ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  -- So `e` is an idempotent in the Jacobson radical, hence `0`.
  exact hne (hidem.eq_zero_of_mem_jacobson (by
    rw [Ring.jacobson_eq_sInf_isMaximal]; exact Submodule.mem_sInf.2 hmem))

/-- Let `Q` be a normal `p`-subgroup of a finite group `G` and `k` a field of characteristic `p`. If
`e, f ∈ k[G]^Q` are commuting idempotents with the same Brauer projection at `Q`, then `e f = e`:
the idempotent `e (1 - f)` has vanishing Brauer projection. -/
private theorem mul_eq_left_of_commute_of_brauerProjection_eq (hQ : IsPGroup p Q)
    {e f : MonoidAlgebra k G} (he : e ∈ conjInvariants k Q) (hf : f ∈ conjInvariants k Q)
    (hee : IsIdempotentElem e) (hff : IsIdempotentElem f) (hef : Commute e f)
    (h : brauerProjection Q e = brauerProjection Q f) : e * f = e := by
  have hf' : 1 - f ∈ conjInvariants k Q := sub_mem (one_mem _) hf
  have h0 : e * (1 - f) = 0 := by
    by_contra hne
    refine brauerProjection_ne_zero_of_isPGroup_of_normal hQ (mul_mem he hf')
      (hee.mul_of_commute ((Commute.one_right e).sub_right hef) hff.one_sub) hne ?_
    rw [brauerProjection_mul hQ he hf', map_sub, brauerProjection_one, h, mul_sub, mul_one,
      ← brauerProjection_mul hQ hf hf, hff.eq, sub_self]
  rw [mul_sub, mul_one, sub_eq_zero] at h0
  exact h0.symm

/-- **Commuting idempotents fixed by a normal `p`-subgroup are determined by their Brauer
projections there.** Let `Q` be a normal `p`-subgroup of a finite group `G` and `k` a field of
characteristic `p`. If `e, f ∈ k[G]^Q` are commuting idempotents with `Br_Q(e) = Br_Q(f)`, then
`e = f`. -/
theorem eq_of_commute_of_brauerProjection_eq (hQ : IsPGroup p Q) {e f : MonoidAlgebra k G}
    (he : e ∈ conjInvariants k Q) (hf : f ∈ conjInvariants k Q) (hee : IsIdempotentElem e)
    (hff : IsIdempotentElem f) (hef : Commute e f)
    (h : brauerProjection Q e = brauerProjection Q f) : e = f := by
  rw [← mul_eq_left_of_commute_of_brauerProjection_eq hQ he hf hee hff hef h, hef.eq,
    mul_eq_left_of_commute_of_brauerProjection_eq hQ hf he hff hee hef.symm h.symm]

/-- **Central idempotents are supported on the centralizer of a normal `p`-subgroup.** Let `Q` be a
normal `p`-subgroup of a finite group `G` and `k` a field of characteristic `p`. The coefficient of
a central idempotent `e` of `k[G]`, for instance of a block idempotent, vanishes at every
`g ∉ C_G(Q)`. -/
theorem coeff_eq_zero_of_notMem_centralizer_of_isPGroup (hQ : IsPGroup p Q)
    {e : MonoidAlgebra k G} (he : e ∈ Subalgebra.center k (MonoidAlgebra k G))
    (hee : IsIdempotentElem e) {g : G} (hg : g ∉ Subgroup.centralizer (Q : Set G)) :
    e.coeff g = 0 := by
  classical
  have heQ := center_le_conjInvariants Q he
  -- `f` has the coefficients of `e` on `C_G(Q)` and `0` elsewhere.
  set f := mapDomainRingHom k (Subgroup.centralizer (Q : Set G)).subtype (brauerProjection Q e)
  have hf (x : G) : f.coeff x = if x ∈ Subgroup.centralizer (Q : Set G) then e.coeff x else 0 :=
    coeff_mapDomainRingHom_brauerProjection Q e x
  have hfQ : f ∈ conjInvariants k Q := by
    refine mem_conjInvariants_iff_coeff.2 fun q hq x ↦ ?_
    by_cases hx : x ∈ Subgroup.centralizer (Q : Set G)
    · rw [(Subgroup.mem_centralizer_iff.1 hx q hq), mul_inv_cancel_right]
    · have hx' : q * x * q⁻¹ ∉ Subgroup.centralizer (Q : Set G) := fun h ↦ hx <| by
        simpa [mul_assoc] using
          Subgroup.Normal.conj_mem (H := Subgroup.centralizer (Q : Set G)) _ h q⁻¹
      rw [hf, hf, ite_eq_right hx, ite_eq_right hx']
  have hff : IsIdempotentElem f := by
    refine IsIdempotentElem.map ?_ (mapDomainRingHom k (Subgroup.centralizer (Q : Set G)).subtype)
    rw [IsIdempotentElem, ← brauerProjection_mul hQ heQ heQ, hee.eq]
  have hBr : brauerProjection Q e = brauerProjection Q f := by
    ext c
    rw [coeff_brauerProjection, coeff_brauerProjection, hf, ite_eq_left c.property]
  rw [eq_of_commute_of_brauerProjection_eq hQ heQ hfQ hee hff
    (Subalgebra.mem_center_iff.1 he f).symm hBr, hf, ite_eq_right hg]

end TauCeti
