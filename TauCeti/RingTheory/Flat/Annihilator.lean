/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.TensorProduct
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.RingTheory.Flat.Ideal
import TauCeti.RingTheory.Ideal.Extended

/-!
# Annihilators under flat scalar extension

Flat extension of scalars preserves the annihilator of a finite module. The finite
generation hypothesis permits testing annihilation on a finite family, whose tensor
product commutes with its product of targets. The cyclic statement applies to the
element `1 ⊗ₜ m`, without any finiteness hypothesis on the ambient module.

Together with right exactness of scalar extension, the finite-module formula also shows that
flat scalar extension preserves the annihilator of a finite cokernel, and of a finite quotient
`M ⧸ Q`, whose scalar extension is the quotient of `S ⊗[R] M` by `Q.baseChange S`.

The cyclic statement also gives a pointwise descent criterion: an element which vanishes over flat
algebras whose spectra jointly cover the maximal ideals of `R` is zero
(`TauCeti.eq_zero_of_forall_exists_flat_one_tmul_eq_zero`).
For a finitely generated ideal `I` of `R` and a flat, possibly noncommutative algebra `S`, the
annihilator of `I S` is the extension of that of `I` (`Ideal.FG.annihilator_map_of_flat`).

These formulas identify the scheme theoretic support of a finite module after flat
base change. The main result is Stacks Project, Lemma 10.40.4,
[Tag 07T8](https://stacks.math.columbia.edu/tag/07T8).
-/

public section

universe w

open TensorProduct

namespace TauCeti

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

/-- For a finite family, flat base change preserves the annihilator of its span. -/
@[simp]
theorem annihilator_flat_baseChange_generators {ι : Type*} [Finite ι]
    [Module.Flat R S] (g : ι → M) :
    (Submodule.span S (Set.range fun i ↦ (1 : S) ⊗ₜ[R] g i)).annihilator =
      (Submodule.span R (Set.range g)).annihilator.map (algebraMap R S) := by
  classical
  let := Fintype.ofFinite ι
  let f : R →ₗ[R] (ι → M) := LinearMap.pi fun i ↦ LinearMap.toSpanSingleton R M (g i)
  have hker : (Submodule.span R (Set.range g)).annihilator = LinearMap.ker f := by
    ext r
    simp [Submodule.mem_annihilator_span, LinearMap.mem_ker, funext_iff,
      LinearMap.pi_apply, f]
  ext s
  rw [hker, f.mem_map_ker_iff_of_flat s, Submodule.mem_annihilator_span]
  constructor
  · intro hs
    apply (TensorProduct.piRight R S S (fun _ : ι ↦ M)).injective
    ext i
    simpa [f, TensorProduct.smul_tmul'] using
      hs ⟨(1 : S) ⊗ₜ[R] g i, ⟨i, rfl⟩⟩
  · intro hs x
    obtain ⟨i, hi⟩ := x.property
    rw [← hi]
    have hi := congrArg (fun z ↦ TensorProduct.piRight R S S (fun _ : ι ↦ M) z i) hs
    simpa [f, TensorProduct.smul_tmul'] using hi

/-- For a flat coefficient algebra, the annihilator of a finite module extends exactly.
This is Stacks Project, Lemma 10.40.4 (Tag 07T8). -/
@[simp]
theorem annihilator_flat_baseChange [Module.Flat R S] [Module.Finite R M] :
    Module.annihilator S (S ⊗[R] M) =
      (Module.annihilator R M).map (algebraMap R S) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  rw [← Submodule.annihilator_top, ← span_one_tmul_eq_top (A := S) hg,
    annihilator_flat_baseChange_generators, hg, Submodule.annihilator_top]

/-- Flat scalar extension preserves the annihilator of the element `1 ⊗ₜ m`.
The ambient module need not be finite. The element annihilator is expressed in the
canonical `Ideal.torsionOf` normal form. -/
@[simp]
theorem element_annihilator_flat_baseChange [Module.Flat R S] (m : M) :
    Ideal.torsionOf S (S ⊗[R] M) ((1 : S) ⊗ₜ[R] m) =
      (Ideal.torsionOf R M m).map (algebraMap R S) := by
  simpa using annihilator_flat_baseChange_generators (S := S) (fun _ : Unit ↦ m)

/-- If `1 ⊗ₜ m` vanishes in a flat scalar extension `S ⊗[R] M`, then `m` is annihilated by an
element outside each prime in the image of `Spec S → Spec R`. -/
theorem exists_notMem_smul_eq_zero_of_one_tmul_eq_zero [Module.Flat R S] {m : M}
    (hm : (1 : S) ⊗ₜ[R] m = 0) {p : PrimeSpectrum R}
    (hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S))) :
    ∃ r ∉ p.asIdeal, r • m = 0 := by
  obtain ⟨q, rfl⟩ := hp
  by_contra! h
  refine q.isPrime.ne_top (top_unique ?_)
  rw [← (Ideal.torsionOf_eq_top_iff S _).2 hm, element_annihilator_flat_baseChange,
    Ideal.map_le_iff_le_comap]
  exact fun r hr ↦ not_not.1 fun hrq ↦ h r hrq ((Ideal.mem_torsionOf_iff m r).1 hr)

/-- **Vanishing is local for the flat topology.** If every maximal ideal of `R` lies in
the image of `Spec S` for some flat `R`-algebra `S` over which `m` becomes zero, then `m = 0`. No
finiteness is assumed of the family of algebras `S`. -/
theorem eq_zero_of_forall_exists_flat_one_tmul_eq_zero {m : M}
    (h : ∀ (P : Ideal R) [hP : P.IsMaximal],
      ∃ (S : Type w) (_ : CommRing S) (_ : Algebra R S), Module.Flat R S ∧
        (⟨P, hP.isPrime⟩ : PrimeSpectrum R) ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
        (1 : S) ⊗ₜ[R] m = 0) : m = 0 := by
  rw [← Ideal.torsionOf_eq_top_iff R]
  by_contra hne
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨S, _, _, _, hS, hm⟩ := h P
  obtain ⟨r, hr, hrm⟩ := exists_notMem_smul_eq_zero_of_one_tmul_eq_zero hm hS
  exact hr (hle ((Ideal.mem_torsionOf_iff m r).2 hrm))

end TauCeti

/-- **Flat extension of scalars preserves annihilators of finitely generated ideals.** Let `S` be a
flat, possibly noncommutative `R`-algebra and `I` a finitely generated ideal of `R`. Then the
annihilator of the extended ideal `I S` is the extension of the annihilator of `I`. -/
theorem Ideal.FG.annihilator_map_of_flat {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    [Module.Flat R S] {I : Ideal R} (hI : I.FG) :
    (I.map (algebraMap R S)).annihilator = I.annihilator.map (algebraMap R S) := by
  -- Both sides turn a finite sum of ideals into an intersection, so `I` may be taken principal.
  obtain ⟨n, g, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  rw [Submodule.span_range_eq_iSup, Ideal.map_iSup, Submodule.annihilator_iSup,
    Submodule.annihilator_iSup, Module.Flat.map_algebraMap_iInf]
  refine iInf_congr fun i ↦ Ideal.ext fun x ↦ ?_
  rw [Ideal.mem_map_algebraMap_iff, ← Module.Flat.torsionBy_eq_annihilator_smul_top,
    Submodule.mem_torsionBy_iff, Algebra.smul_def, Algebra.commutes, Ideal.submodule_span_eq,
    Ideal.map_span, Set.image_singleton, Submodule.mem_annihilator]
  refine ⟨fun h ↦ h _ (Ideal.mem_span_singleton_self _), fun h y hy ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  rw [smul_eq_mul, ← Algebra.commutes, ← mul_assoc, h, zero_mul]

namespace LinearMap

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Flat scalar extension preserves the annihilator of a finite cokernel. Neither the domain nor
the codomain need be finite. -/
@[simp]
theorem cokernel_annihilator_flat_baseChange [Module.Flat R S] (f : M →ₗ[R] N)
    [Module.Finite R (N ⧸ range f)] :
    Module.annihilator S ((S ⊗[R] N) ⧸ range (f.baseChange S)) =
      (Module.annihilator R (N ⧸ range f)).map (algebraMap R S) := by
  calc
    _ = Module.annihilator S (S ⊗[R] (N ⧸ range f)) :=
      (f.cokernelBaseChangeEquiv (S := S)).annihilator_eq.symm
    _ = _ := TauCeti.annihilator_flat_baseChange

end LinearMap

namespace Submodule

open LinearMap

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M]

/-- Flat scalar extension preserves the annihilator of a finite quotient: the annihilator of
`(S ⊗[R] M) ⧸ Q.baseChange S` is the extension of that of `M ⧸ Q`. Only the quotient need be
finite, not `M` or `Q`. -/
@[simp]
theorem quotient_annihilator_flat_baseChange [Module.Flat R S] (Q : Submodule R M)
    [Module.Finite R (M ⧸ Q)] :
    Module.annihilator S ((S ⊗[R] M) ⧸ Q.baseChange S) =
      (Module.annihilator R (M ⧸ Q)).map (algebraMap R S) := by
  -- `Q.baseChange S` is by definition the range of `Q.subtype.baseChange S`, so this is the
  -- cokernel statement for `Q.subtype`, whose range is `Q`.
  have : Module.Finite R (M ⧸ range Q.subtype) := by rwa [Submodule.range_subtype]
  rw [baseChange]
  have h := cokernel_annihilator_flat_baseChange (S := S) Q.subtype
  rwa [Submodule.range_subtype] at h

end Submodule
