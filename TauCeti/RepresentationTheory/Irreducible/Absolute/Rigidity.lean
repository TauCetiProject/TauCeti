/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.RepresentationTheory.Irreducible.Absolute.Independence
import TauCeti.RepresentationTheory.Lattice

/-!
# Representations over a principal ideal domain are determined by their closed fibres

Let `A` be a principal ideal domain whose Jacobson radical is zero: a field, or a principal ideal
domain with infinitely many maximal ideals
(`TauCeti.Ring.jacobson_eq_bot_of_infinite_setOf_isMaximal`), such as `ℤ` or a polynomial ring
`L[T]` over a field. Let `ρ` and `σ` be representations of a monoid `G`
on finite free `A`-modules `V` and `W`. If at every maximal ideal `m` the fibre of `ρ` over the
residue field `κ(m)` is absolutely irreducible and equivalent to the fibre of `σ`, then `ρ` and `σ`
are equivalent over `A`
(`Representation.nonempty_equiv_of_nonempty_equiv_baseChange_residueField`). This is how a family
of Galois representations over a ring of Weil–Deligne types is identified from its closed fibres.

The argument holds in every characteristic. It compares traces only after showing that the generic
fibres are absolutely irreducible, since in positive characteristic irreducible representations
with equal traces need not be equivalent.

* **Generic absolute irreducibility.** Absolute irreducibility of one fibre `k ⊗ ρ`, over any field
  `k` that is an `A`-algebra, passes to `K ⊗ ρ` for every field `K` containing `A`
  (`Representation.isAbsolutelyIrreducible_baseChange_of_baseChange`). In coordinates, some
  `n²` of the matrices `ρ g` have a determinant that is nonzero in `k`, hence in `K`.
* **Traces.** The traces of `ρ g` and `σ g` agree modulo every maximal ideal, since the fibres are
  equivalent, so they agree when the Jacobson radical vanishes
  (`Representation.trace_eq_of_nonempty_equiv_baseChange_residueField`). Absolutely irreducible
  representations with the same character are equivalent, so the generic fibres are equivalent,
  and clearing denominators gives a nonzero intertwining map `V → W`.
* **Integral isomorphism.** Dividing a nonzero intertwining map by the greatest common divisor of
  its matrix entries gives one that is nonzero on every closed fibre
  (`Representation.IntertwiningMap.exists_eq_smul_and_baseChange_ne_zero`). By Schur's lemma it is
  bijective on every closed fibre, so its determinant lies in no maximal ideal and it is an
  isomorphism (`Representation.IntertwiningMap.nonempty_equiv_of_baseChange_ne_zero`).

An `A`-algebra `E` acting `A`-linearly and commuting with `G` is covered by taking for the
monoid the product of `G` with the multiplicative monoid of `E`, acting by `(e, g) ↦ e ∘ ρ g`.

The vanishing of the Jacobson radical cannot be dropped. Over a discrete valuation ring, a
representation with absolutely irreducible reduction and its twist by an unramified character
congruent to `1` have equivalent reductions but, in general, different determinants.

## Main results

* `Representation.isAbsolutelyIrreducible_baseChange_of_baseChange`: absolute irreducibility of one
  fibre of a representation on a finite free module passes to every field containing the ring.
* `Representation.isAbsolutelyIrreducible_of_baseChange`: over a field, absolute irreducibility
  descends from any extension of scalars.
* `Representation.trace_eq_of_nonempty_equiv_baseChange_residueField`: representations with
  equivalent closed fibres over a ring with zero Jacobson radical have the same traces.
* `Representation.IntertwiningMap.exists_eq_smul_and_baseChange_ne_zero`: over a principal ideal
  domain, a nonzero intertwining map is a multiple of one that is nonzero on every closed fibre.
* `Representation.IntertwiningMap.nonempty_equiv_of_baseChange_ne_zero`: an intertwining map that
  is nonzero on every closed fibre between representations with irreducible closed fibres is an
  equivalence.
* `Representation.nonempty_equiv_of_nonempty_equiv_baseChange_residueField`: the rigidity theorem.

## References

* P. Colmez, G. Dospinescu, W. Nizioł, *Factorisation de la cohomologie étale p-adique de la tour
  de Drinfeld*, Forum Math. Pi 11 (2023), e16, Lemme 5.12.
-/

public section

open TensorProduct

namespace Representation

variable {A G V W : Type*} [CommRing A] [Monoid G]
  [AddCommGroup V] [Module A V] [Module.Free A V] [Module.Finite A V]
  [AddCommGroup W] [Module A W] [Module.Free A W] [Module.Finite A W]
  {ρ : Representation A G V} {σ : Representation A G W}

omit [Module.Free A V] [Module.Finite A V] in
/-- After extending scalars to a field `L`, the operators `ρ g` span the endomorphisms exactly
when their matrix coordinates in a basis `b`, read in `L`, span the coordinate space. -/
private theorem span_range_baseChange_eq_top_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A V) (L : Type*) [Field L] [Algebra A L] :
    Submodule.span L (Set.range (baseChange L ρ)) = ⊤ ↔
      Submodule.span L (Set.range fun g ↦ algebraMap A L ∘ fun ij : ι × ι ↦
        LinearMap.toMatrix b b (ρ g) ij.1 ij.2) = ⊤ := by
  -- Coordinates on `End_L(L ⊗ V)` in the basis extended from `b`.
  let Ψ : Module.End L (L ⊗[A] V) ≃ₗ[L] (ι × ι → L) :=
    (LinearMap.toMatrix (Algebra.TensorProduct.basis L b) (Algebra.TensorProduct.basis L b)).trans
      ((Matrix.ofLinearEquiv L).symm.trans (LinearEquiv.curry L L ι ι).symm)
  have hΨ : (Set.range fun g ↦ algebraMap A L ∘ fun ij : ι × ι ↦
      LinearMap.toMatrix b b (ρ g) ij.1 ij.2) = Ψ.toLinearMap '' Set.range (baseChange L ρ) := by
    rw [← Set.range_comp]
    congr 1
    funext g
    ext ⟨i, j⟩
    simp [Ψ, LinearMap.toMatrix_baseChange]
  rw [hΨ, Submodule.span_image, Submodule.map_eq_top_iff]

/-- **Absolute irreducibility spreads from one fibre to the generic fibre.** For a representation
of a monoid on a finite free module over a commutative ring `A`, if the fibre over some field `k`
is absolutely irreducible, then so is the fibre over every field `K` into which `A` embeds. -/
theorem isAbsolutelyIrreducible_baseChange_of_baseChange {k K : Type*} [Field k] [Field K]
    [Algebra A k] [Algebra A K] [FaithfulSMul A K] (h : (baseChange k ρ).IsAbsolutelyIrreducible) :
    (baseChange K ρ).IsAbsolutelyIrreducible := by
  classical
  have : Nontrivial A := (algebraMap A k).domain_nontrivial
  have hpos := h.finrank_pos
  rw [Module.finrank_baseChange] at hpos
  refine ⟨by rwa [Module.finrank_baseChange], ?_⟩
  have h' := h.span_range_eq_top
  rw [span_range_baseChange_eq_top_iff (Module.Free.chooseBasis A V)] at h' ⊢
  exact TauCeti.span_range_algebraMap_comp_eq_top_of_span_eq_top h'

/-- **Equivalent closed fibres force equal traces.** Over a commutative ring with zero Jacobson
radical, if two representations on finite free modules have equivalent fibres at every maximal
ideal, then every element of the monoid acts with the same trace in both. -/
theorem trace_eq_of_nonempty_equiv_baseChange_residueField (hA : Ring.jacobson A = ⊥)
    (h : ∀ (m : Ideal A) [m.IsMaximal],
      Nonempty ((baseChange m.ResidueField ρ).Equiv (baseChange m.ResidueField σ))) (g : G) :
    LinearMap.trace A V (ρ g) = LinearMap.trace A W (σ g) := by
  rw [← sub_eq_zero, ← Ideal.mem_bot, ← hA, Ring.jacobson_eq_sInf_isMaximal]
  refine Ideal.mem_sInf.mpr fun m (hm : m.IsMaximal) ↦ ?_
  obtain ⟨e⟩ := h m
  -- The fibre operators are conjugate, so their traces, the reductions of the traces, agree.
  have := LinearMap.trace_conj' (baseChange m.ResidueField ρ g) e.toLinearEquiv
  rw [e.conj_apply_self] at this
  simp only [baseChange_apply, LinearMap.trace_baseChange] at this
  rw [← Ideal.algebraMap_residueField_eq_zero, map_sub, this, sub_self]

/-- **Primitive intertwining maps.** Over a principal ideal domain, a nonzero intertwining map
between representations on finite free modules is a multiple of an intertwining map that stays
nonzero on the fibre at every maximal ideal: divide its matrix by the greatest common divisor of
the entries. -/
theorem IntertwiningMap.exists_eq_smul_and_baseChange_ne_zero [IsDomain A] [IsPrincipalIdealRing A]
    (f : IntertwiningMap ρ σ) (hf : f ≠ 0) :
    ∃ (c : A) (φ : IntertwiningMap ρ σ), f = c • φ ∧
      ∀ (m : Ideal A) [m.IsMaximal], φ.baseChange m.ResidueField ≠ 0 := by
  classical
  let bV := Module.Free.chooseBasis A V
  let bW := Module.Free.chooseBasis A W
  let M := LinearMap.toMatrix bV bW f.toLinearMap
  -- `c` generates the ideal of the entries of `M`, and `M = c • N`.
  let I : Ideal A := Ideal.span (Set.range fun ij : _ × _ ↦ M ij.1 ij.2)
  let c := Submodule.IsPrincipal.generator I
  choose N hN using fun i j ↦ (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp
    (Ideal.subset_span ⟨(i, j), rfl⟩ : M i j ∈ I)
  replace hN (i j) : M i j = N i j * c := (hN i j).trans (smul_eq_mul ..)
  have hc : c ≠ 0 := fun hc0 ↦ hf <| IntertwiningMap.ext <| (LinearMap.toMatrix bV bW).injective <|
    Matrix.ext fun i j ↦ (hN i j).trans (by simp [hc0])
  let φ : V →ₗ[A] W := Matrix.toLin bV bW (Matrix.of N)
  have hfφ : f.toLinearMap = c • φ := (LinearMap.toMatrix bV bW).injective <|
    Matrix.ext fun i j ↦ by simpa [φ, mul_comm] using hN i j
  -- Intertwining descends from `c • φ` to `φ`, since `W` is torsion-free.
  have hφ (g : G) : φ ∘ₗ ρ g = σ g ∘ₗ φ := LinearMap.ext fun v ↦ smul_right_injective W hc <| by
    simpa [hfφ] using congr($(f.isIntertwining' g) v)
  refine ⟨c, ⟨φ, hφ⟩, IntertwiningMap.ext (by simpa using hfφ), fun m _ h0 ↦ ?_⟩
  -- The entries of `N` generate the unit ideal, so they do not all lie in `m`.
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp
    (Submodule.IsPrincipal.generator_mem I)
  have h1 : ∑ ij, a ij * N ij.1 ij.2 = 1 := mul_right_cancel₀ hc <| by
    simpa [hN, Finset.sum_mul, mul_assoc] using ha
  refine m.ne_top_iff_one.mp ‹m.IsMaximal›.ne_top (h1 ▸ m.sum_mem fun ij _ ↦ m.mul_mem_left _ ?_)
  have := congr(LinearMap.toMatrix (Algebra.TensorProduct.basis m.ResidueField bV)
    (Algebra.TensorProduct.basis m.ResidueField bW) $(congrArg IntertwiningMap.toLinearMap h0)
    ij.1 ij.2)
  simpa [φ, LinearMap.toMatrix_baseChange, Ideal.algebraMap_residueField_eq_zero] using this

/-- **An intertwining map that is nonzero on every closed fibre is an equivalence** when the closed
fibres of both representations are irreducible. By Schur's lemma it is bijective on every closed
fibre, so its determinant lies in no maximal ideal. -/
theorem IntertwiningMap.nonempty_equiv_of_baseChange_ne_zero (φ : IntertwiningMap ρ σ)
    (hρ : ∀ (m : Ideal A) [m.IsMaximal],
      (Representation.baseChange m.ResidueField ρ).IsIrreducible)
    (hσ : ∀ (m : Ideal A) [m.IsMaximal],
      (Representation.baseChange m.ResidueField σ).IsIrreducible)
    (hφ : ∀ (m : Ideal A) [m.IsMaximal], φ.baseChange m.ResidueField ≠ 0) :
    Nonempty (ρ.Equiv σ) := by
  classical
  rcases subsingleton_or_nontrivial A with hA | hA
  · have := Module.subsingleton A V
    have := Module.subsingleton A W
    exact ⟨.mk (.ofSubsingleton V W) fun g ↦ Subsingleton.elim _ _⟩
  have hbij (m : Ideal A) [m.IsMaximal] : Function.Bijective (φ.baseChange m.ResidueField) :=
    have := hρ m
    have := hσ m
    (IsIrreducible.bijective_or_eq_zero _).resolve_right (hφ m)
  obtain ⟨m₀, hm₀⟩ := Ideal.exists_maximal A
  have hn : Module.finrank A W = Module.finrank A V := by
    simpa [Module.finrank_baseChange] using (LinearEquiv.ofBijective _ (hbij m₀)).finrank_eq.symm
  let bV := Module.finBasis A V
  let bW := Module.finBasisOfFinrankEq A W hn
  have hdet : IsUnit (LinearMap.toMatrix bV bW φ.toLinearMap).det := by
    by_contra hd
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (Ideal.span_singleton_eq_top.not.mpr hd)
    let e := LinearEquiv.ofBijective _ (hbij m)
    have he : (e : _ →ₗ[m.ResidueField] _) = φ.toLinearMap.baseChange m.ResidueField :=
      LinearMap.ext fun x ↦ by simp [e, LinearEquiv.ofBijective_apply]
    have := e.isUnit_det (Algebra.TensorProduct.basis m.ResidueField bV)
      (Algebra.TensorProduct.basis m.ResidueField bW)
    rw [he, LinearMap.toMatrix_baseChange, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      Ideal.algebraMap_residueField_eq_zero.mpr (hle (Ideal.mem_span_singleton_self _))] at this
    exact not_isUnit_zero this
  exact ⟨.mk (LinearEquiv.ofIsUnitDet hdet) φ.isIntertwining'⟩

/-- **Rigidity over principal ideal domains.** Let `A` be a principal ideal domain with zero
Jacobson radical, for instance a field or a principal ideal domain with infinitely many maximal
ideals. Two representations of a monoid on finite free `A`-modules whose fibres at every maximal
ideal are absolutely irreducible and equivalent are equivalent. -/
theorem nonempty_equiv_of_nonempty_equiv_baseChange_residueField [IsDomain A]
    [IsPrincipalIdealRing A] (hA : Ring.jacobson A = ⊥)
    (hρ : ∀ (m : Ideal A) [m.IsMaximal], (baseChange m.ResidueField ρ).IsAbsolutelyIrreducible)
    (h : ∀ (m : Ideal A) [m.IsMaximal],
      Nonempty ((baseChange m.ResidueField ρ).Equiv (baseChange m.ResidueField σ))) :
    Nonempty (ρ.Equiv σ) := by
  have hσ (m : Ideal A) [m.IsMaximal] : (baseChange m.ResidueField σ).IsAbsolutelyIrreducible :=
    (h m).some.isAbsolutelyIrreducible_iff.mp (hρ m)
  -- The generic fibres are absolutely irreducible with the same character, hence equivalent.
  obtain ⟨m₀, _⟩ := Ideal.exists_maximal A
  let F := FractionRing A
  have hρF := isAbsolutelyIrreducible_baseChange_of_baseChange (K := F) (hρ m₀)
  have hσF := isAbsolutelyIrreducible_baseChange_of_baseChange (K := F) (hσ m₀)
  have := hσF.isIrreducible
  have := hσF.finiteDimensional
  obtain ⟨e⟩ := nonempty_equiv_of_character_eq_of_isAbsolutelyIrreducible hρF
    (σ := baseChange F σ) <| funext fun g ↦ by
    simp [character, trace_eq_of_nonempty_equiv_baseChange_residueField hA h g]
  -- Clearing denominators gives a nonzero intertwining map over `A`.
  obtain ⟨f, f', s, hff', -⟩ := e.exists_intertwiningMap_comp_eq_smul (nonZeroDivisors A)
    (fun s ↦ smul_right_injective V (nonZeroDivisors.coe_ne_zero s))
    (fun s ↦ smul_right_injective W (nonZeroDivisors.coe_ne_zero s))
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := A) <| by
    simpa using hρF.finrank_pos
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hf : f ≠ 0 := fun hf0 ↦ smul_ne_zero (nonZeroDivisors.coe_ne_zero s) hv <| by
    simpa [hf0] using (hff' v).symm
  obtain ⟨-, φ, -, hφ⟩ := f.exists_eq_smul_and_baseChange_ne_zero hf
  exact φ.nonempty_equiv_of_baseChange_ne_zero (fun m _ ↦ (hρ m).isIrreducible)
    (fun m _ ↦ (hσ m).isIrreducible) hφ

section Descent

variable {k K G V : Type*} [Field k] [Field K] [Algebra k K] [Monoid G] [AddCommGroup V]
  [Module k V]

/-- **Absolute irreducibility descends along field extensions.** A representation over a field
`k` that becomes absolutely irreducible after extending scalars to some field `K` is already
absolutely irreducible. -/
theorem isAbsolutelyIrreducible_of_baseChange {ρ : Representation k G V}
    (h : (baseChange K ρ).IsAbsolutelyIrreducible) : ρ.IsAbsolutelyIrreducible :=
  have : FiniteDimensional k V := Module.finite_of_finrank_pos <| by
    simpa only [Module.finrank_baseChange] using h.finrank_pos
  (Equiv.mk (_root_.TensorProduct.lid k V) fun g ↦ by ext; simp).isAbsolutelyIrreducible_iff.mp
    (isAbsolutelyIrreducible_baseChange_of_baseChange (K := k) h)

end Descent

end Representation
