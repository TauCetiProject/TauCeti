/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Ring.Pi
import Mathlib.GroupTheory.CosetCover
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.LittleWedderburn

/-!
# Separating finitely many ring homomorphisms by one element

Let `φ` and `ψ₁, …, ψₙ` be ring homomorphisms from a ring `S` to a domain. If every `ψᵢ` is
different from `φ`, then a single element `s` of `S` satisfies `ψᵢ s ≠ φ s` for all `i`
(`RingHom.exists_forall_apply_ne`). This is a form of the primitive element theorem without fields
or separability: applied to the embeddings of a finite separable extension, it gives an element
with distinct conjugates. Neither ring needs to be commutative.

The elements where `φ` and `ψᵢ` agree form a subring `Eᵢ`, and the claim is that finitely many
of these do not cover `S`. By B. H. Neumann's lemma only the `Eᵢ` of finite index matter. If `Eᵢ`
has finite index, then `φ` and `ψᵢ` have finite image
(`RingHom.finite_range_of_finiteIndex_eqLocus`). A finite domain is a field, so `S` may be replaced
by its image in a finite product of finite fields, which is commutative, and the kernels are
maximal ideals. By the Chinese remainder theorem some `s` generates the multiplicative group of the
finite field `S ⧸ ker φ` and lies in every `ker ψᵢ` different from `ker φ`. It separates `φ` from
these `ψᵢ`, and from the remaining ones because a homomorphism with kernel `ker φ` is determined by
its value at `s`.

## Main results

* `RingHom.finite_range_of_finiteIndex_eqLocus`: if distinct ring homomorphisms to a domain agree
  on a subring of finite additive index, then they have finite image.
* `RingHom.exists_forall_apply_ne`: finitely many ring homomorphisms to a domain which differ from
  a given one are separated from it by a single element.

## References

* B. H. Neumann, *Groups covered by permutable subsets*, J. London Math. Soc. 29 (1954), 236–248,
  for the covering lemma.
-/

public section

open scoped Pointwise

namespace RingHom

variable {S Ω : Type*} [Ring S] [Ring Ω] [IsDomain Ω]

/-- If two distinct ring homomorphisms to a domain agree on a subring of finite additive index,
then the first of them, and by symmetry the second, has finite image. -/
theorem finite_range_of_finiteIndex_eqLocus (φ : S →+* Ω) {ψ : S →+* Ω} (h : φ ≠ ψ)
    (hfin : (φ.eqLocus ψ).toAddSubgroup.FiniteIndex) : (Set.range φ).Finite := by
  let δ : S →+ Ω := (φ : S →+ Ω) - (ψ : S →+ Ω)
  have hδ (s : S) : δ s = φ s - ψ s := by simp [δ]
  have hker : δ.ker = (φ.eqLocus ψ).toAddSubgroup := by
    ext s
    simp [AddMonoidHom.mem_ker, hδ, sub_eq_zero]
  have hrange : (Set.range δ).Finite := by
    have := hfin.index_ne_zero
    rw [← hker, AddSubgroup.index_ker] at this
    exact Nat.finite_of_card_ne_zero this
  obtain ⟨t, ht⟩ := DFunLike.exists_ne h
  -- `φ s * δ t = δ (s * t) - δ s * ψ t` takes finitely many values, and `δ t ≠ 0`.
  refine (((hrange.prod hrange).image fun x ↦ x.1 - x.2 * ψ t).preimage
    (f := fun x ↦ x * δ t) ?_).subset ?_
  · exact (mul_left_injective₀ (by simpa [hδ, sub_eq_zero] using ht)).injOn
  · rintro _ ⟨s, rfl⟩
    exact ⟨(δ (s * t), δ s), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, by simp [hδ, sub_mul, mul_sub]⟩

/-- If a ring homomorphism has finite image, then its range is finite as a type. -/
private theorem finite_coe_range {R T : Type*} [Ring R] [Ring T] {χ : R →+* T}
    (h : (Set.range χ).Finite) : Finite χ.range := by
  rw [← coe_range] at h
  exact h.to_subtype

/-- The nonzero values of a ring homomorphism to a domain with finite image are the powers of a
single value. -/
private theorem exists_forall_exists_pow_eq {φ : S →+* Ω} (h : (Set.range φ).Finite) :
    ∃ z, φ z ≠ 0 ∧ ∀ x, φ x ≠ 0 → ∃ n : ℕ, φ z ^ n = φ x := by
  have : Finite φ.range := finite_coe_range h
  let := (Finite.isDomain_to_isField φ.range).toField
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_monoid_generator (α := φ.rangeˣ)
  obtain ⟨z, hz⟩ := (ζ : φ.range).property
  refine ⟨z, fun h0 ↦ ζ.ne_zero (Subtype.ext (by rw [← hz, h0, Subring.coe_zero])), fun x hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := hζ (Units.mk0 ⟨φ x, x, rfl⟩ fun h0 ↦ hx (by simpa using congr(($h0 : Ω))))
  exact ⟨n, by simpa [hz] using congr(((($hn : φ.rangeˣ) : φ.range) : Ω))⟩

/-- `RingHom.exists_forall_apply_ne` for a commutative source and maps with finite image. -/
private theorem exists_forall_apply_ne_of_commRing {S ι : Type*} [CommRing S] [Finite ι]
    {φ : S →+* Ω} {ψ : ι → S →+* Ω} (h : ∀ i, ψ i ≠ φ) (hφ : (Set.range φ).Finite)
    (hψ : ∀ i, (Set.range (ψ i)).Finite) : ∃ s, ∀ i, ψ i s ≠ φ s := by
  have hmax {χ : S →+* Ω} (hχ : (Set.range χ).Finite) : (ker χ).IsMaximal := by
    have : Finite χ.range := finite_coe_range hχ
    exact Ideal.Quotient.maximal_of_isField _
      ((quotientKerEquivRange χ).toMulEquiv.isField (Finite.isDomain_to_isField χ.range))
  -- An element `b` in every `ker (ψ i) ≠ ker φ` with `φ b = 1`.
  obtain ⟨b, hb, hφb⟩ : ∃ b, (∀ i, ker (ψ i) ≠ ker φ → ψ i b = 0) ∧ φ b = 1 := by
    have := Fintype.ofFinite {i // ker (ψ i) ≠ ker φ}
    have hcop : ker φ ⊔ ⨅ i ∈ (Finset.univ : Finset {i // ker (ψ i) ≠ ker φ}), ker (ψ i) = ⊤ :=
      Ideal.sup_iInf_eq_top fun i _ ↦ (hmax hφ).coprime_of_ne (hmax (hψ i)) i.property.symm
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hcop)
    simp only [Submodule.mem_iInf] at hb
    exact ⟨b, fun i hi ↦ hb ⟨i, hi⟩ (Finset.mem_univ _),
      by simpa [mem_ker.mp ha] using congr(φ $hab)⟩
  obtain ⟨z, hz, hpow⟩ := exists_forall_exists_pow_eq hφ
  refine ⟨b * z, fun i his ↦ ?_⟩
  by_cases hker : ker (ψ i) = ker φ
  · -- `φ` and `ψ i` agree at `b * z`, whose powers represent all nonzero classes modulo `ker φ`.
    refine h i (RingHom.ext fun x ↦ ?_)
    by_cases hx : φ x = 0
    · rw [hx, ← mem_ker, hker, mem_ker, hx]
    · obtain ⟨n, hn⟩ := hpow x hx
      have hmem : (b * z) ^ n - x ∈ ker (ψ i) := by simp [hker, mem_ker, hφb, hn]
      rw [mem_ker, map_sub, sub_eq_zero, map_pow, his] at hmem
      rw [← hmem, map_mul, hφb, one_mul, hn]
  · exact hz (by simpa [hφb, hb i hker] using his.symm)

/-- `RingHom.exists_forall_apply_ne` for maps with finite image. -/
private theorem exists_forall_apply_ne_of_finite_range {ι : Type*} [Finite ι] {φ : S →+* Ω}
    {ψ : ι → S →+* Ω} (h : ∀ i, ψ i ≠ φ) (hφ : (Set.range φ).Finite)
    (hψ : ∀ i, (Set.range (ψ i)).Finite) : ∃ s, ∀ i, ψ i s ≠ φ s := by
  -- The common image of `S` under these maps is commutative, since finite domains are fields.
  let χ (o : Option ι) : S →+* Ω := o.elim φ ψ
  have hχ (o) : (Set.range (χ o)).Finite := by cases o; exacts [hφ, hψ _]
  let P : S →+* (Option ι → Ω) := RingHom.pi χ
  let ev (o) : P.range →+* Ω := (Pi.evalRingHom _ o).comp P.range.subtype
  -- By construction, evaluation at `o` on the image of `s` is `χ o s`, and an element of the image
  -- is the function of its evaluations.
  have hev (o s) : ev o (P.rangeRestrict s) = χ o s := rfl
  have hext {a b : P.range} (hab : ∀ o, ev o a = ev o b) : a = b := Subtype.ext (funext hab)
  let : CommRing P.range :=
    { mul_comm := by
        rw [P.rangeRestrict_surjective.forall₂]
        refine fun x y ↦ hext fun o ↦ ?_
        have : Finite (χ o).range := finite_coe_range (hχ o)
        have := (Finite.isDomain_to_isField (χ o).range).mul_comm ((χ o).rangeRestrict x)
          ((χ o).rangeRestrict y)
        simpa only [map_mul, hev, Subring.coe_mul, coe_rangeRestrict] using congr(($this : Ω)) }
  have hrange (o) : (Set.range (ev o)).Finite := by
    rw [← P.rangeRestrict_surjective.range_comp, show ev o ∘ P.rangeRestrict = χ o from
      funext (hev o)]
    exact hχ o
  have hne (i : ι) : ev (some i) ≠ ev none := fun heq ↦ h i <| RingHom.ext fun s ↦ by
    simpa only [hev, χ, Option.elim_none, Option.elim_some] using congr($heq (P.rangeRestrict s))
  obtain ⟨t, ht⟩ := exists_forall_apply_ne_of_commRing hne (hrange _) fun _ ↦ hrange _
  obtain ⟨s, rfl⟩ := P.rangeRestrict_surjective t
  exact ⟨s, fun i ↦ by simpa only [hev, χ, Option.elim_none, Option.elim_some] using ht i⟩

/-- **Separating finitely many ring homomorphisms.** Let `φ` and finitely many `ψ i` be ring
homomorphisms from a ring `S` to a domain, with `ψ i ≠ φ` for all `i`. Then a single element `s`
of `S` satisfies `ψ i s ≠ φ s` for all `i`. -/
theorem exists_forall_apply_ne {ι : Type*} [Finite ι] (φ : S →+* Ω) {ψ : ι → S →+* Ω}
    (h : ∀ i, ψ i ≠ φ) : ∃ s, ∀ i, ψ i s ≠ φ s := by
  classical
  have := Fintype.ofFinite ι
  by_contra! hcov
  -- The equalizers `E i` cover `S`, and by Neumann's lemma those of finite index suffice.
  let E (i : ι) : AddSubgroup S := ((ψ i).eqLocus φ).toAddSubgroup
  have hE {i s} : s ∈ E i ↔ ψ i s = φ s :=
    Subring.mem_toAddSubgroup.trans mem_eqLocus
  have hcover : ⋃ i ∈ (Finset.univ : Finset ι), (0 : S) +ᵥ (E i : Set S) = Set.univ :=
    Set.eq_univ_of_forall fun s ↦ by simpa [hE] using hcov s
  have hcover' (s : S) : ∃ i : {i // (E i).FiniteIndex}, ψ i s = φ s := by
    simpa [hE] using
      (Set.eq_univ_iff_forall.mp (AddSubgroup.leftCoset_cover_filter_finiteIndex hcover)) s
  have hψ (i : {i // (E i).FiniteIndex}) : (Set.range (ψ i)).Finite :=
    (ψ i).finite_range_of_finiteIndex_eqLocus (h i) i.property
  have hφ : (Set.range φ).Finite := by
    obtain ⟨i, -⟩ := hcover' 0
    refine φ.finite_range_of_finiteIndex_eqLocus (h i).symm ?_
    rw [show φ.eqLocus (ψ i) = (ψ i).eqLocus φ from
      Subring.ext fun _ ↦ mem_eqLocus.trans (eq_comm.trans mem_eqLocus.symm)]
    exact i.property
  obtain ⟨s, hs⟩ := exists_forall_apply_ne_of_finite_range
    (fun i : {i // (E i).FiniteIndex} ↦ h i) hφ hψ
  obtain ⟨i, hi⟩ := hcover' s
  exact hs i hi

end RingHom
