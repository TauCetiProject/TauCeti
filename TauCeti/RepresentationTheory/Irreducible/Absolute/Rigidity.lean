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
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.RepresentationTheory.BaseChange.Pi
import TauCeti.RepresentationTheory.BaseChange.Tower
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange
import TauCeti.RepresentationTheory.Irreducible.Absolute.Independence
import TauCeti.RepresentationTheory.Lattice

/-!
# Representations over principal ideal domains are determined by their closed fibres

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

The statement extends to a finite product `R` of such principal ideal domains `A i`, for
representations on finitely generated projective `R`-modules
(`Representation.nonempty_equiv_of_nonempty_equiv_baseChange_residueField_pi`). Such a module
splits along the factors (`Representation.nonempty_equiv_iff_forall_nonempty_equiv_baseChange`),
each factor `A i ⊗[R] V` is free over `A i`, and the maximal ideals of `A i` lie over maximal ideals
of `R` whose residue fields embed in theirs, so the hypotheses pass to each factor.

The vanishing of the Jacobson radical cannot be dropped. Over a discrete valuation ring, a
representation with absolutely irreducible reduction and its twist by an unramified character
congruent to `1` have equivalent reductions but, in general, different determinants.

## Main results

* `Representation.trace_eq_of_nonempty_equiv_baseChange_residueField`: representations with
  equivalent closed fibres over a ring with zero Jacobson radical have the same traces.
* `Representation.IntertwiningMap.exists_eq_smul_and_baseChange_ne_zero`: over a principal ideal
  domain, a nonzero intertwining map is a multiple of one that is nonzero on every closed fibre.
* `Representation.IntertwiningMap.nonempty_equiv_of_baseChange_ne_zero`: an intertwining map that
  is nonzero on every closed fibre between representations with irreducible closed fibres is an
  equivalence.
* `Representation.nonempty_equiv_of_nonempty_equiv_baseChange_residueField`: the rigidity theorem.
* `Representation.nonempty_equiv_of_nonempty_equiv_baseChange_residueField_pi`: the rigidity
  theorem over a finite product of principal ideal domains.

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

section Pi

variable {R G V W ι : Type*} [CommRing R] [Monoid G]
  [AddCommGroup V] [Module R V] [Module.Projective R V] [Module.Finite R V]
  [AddCommGroup W] [Module R W] [Module.Projective R W] [Module.Finite R W]
  {ρ : Representation R G V} {σ : Representation R G W}
  [Finite ι] {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
  [∀ i, IsPrincipalIdealRing (A i)] [∀ i, Algebra R (A i)]

/-- **Rigidity over a finite product of principal ideal domains.** Let `R` be a finite product of
principal ideal domains `A i` with zero Jacobson radical, in the sense that `R → ∀ i, A i` is
bijective. Two representations of a monoid on finitely generated projective `R`-modules whose
fibres at every maximal ideal are absolutely irreducible and equivalent are equivalent. -/
theorem nonempty_equiv_of_nonempty_equiv_baseChange_residueField_pi
    (hR : Function.Bijective (algebraMap R (∀ i, A i))) (hA : ∀ i, Ring.jacobson (A i) = ⊥)
    (hρ : ∀ (m : Ideal R) [m.IsMaximal], (baseChange m.ResidueField ρ).IsAbsolutelyIrreducible)
    (h : ∀ (m : Ideal R) [m.IsMaximal],
      Nonempty ((baseChange m.ResidueField ρ).Equiv (baseChange m.ResidueField σ))) :
    Nonempty (ρ.Equiv σ) := by
  refine (nonempty_equiv_iff_forall_nonempty_equiv_baseChange hR).mpr fun i ↦ ?_
  have hsurj : Function.Surjective (algebraMap R (A i)) :=
    (Function.surjective_eval i).comp hR.2
  -- A maximal ideal `m` of `A i` lies over the maximal ideal `M` of `R`, and the fibres of the
  -- factor at `m` are the extensions of the fibres of `ρ` and `σ` at `M` along `κ(M) → κ(m)`.
  have key (m : Ideal (A i)) [m.IsMaximal] :
      (baseChange m.ResidueField (baseChange (A i) ρ)).IsAbsolutelyIrreducible ∧
        Nonempty ((baseChange m.ResidueField (baseChange (A i) ρ)).Equiv
          (baseChange m.ResidueField (baseChange (A i) σ))) := by
    let M := m.comap (algebraMap R (A i))
    have : M.IsMaximal := Ideal.comap_isMaximal_of_surjective _ hsurj
    let f := Ideal.ResidueField.mapₐ M m (Algebra.ofId R (A i)) rfl
    let := f.toAlgebra
    have := IsScalarTower.of_algHom f
    let eρ := (baseChangeTransEquiv (A i) m.ResidueField ρ).trans
      (baseChangeTransEquiv M.ResidueField m.ResidueField ρ).symm
    let eσ := (baseChangeTransEquiv (A i) m.ResidueField σ).trans
      (baseChangeTransEquiv M.ResidueField m.ResidueField σ).symm
    exact ⟨eρ.isAbsolutelyIrreducible_iff.mpr (isAbsolutelyIrreducible_baseChange_iff.mpr (hρ M)),
      ⟨eρ.trans (((h M).some.baseChange m.ResidueField).trans eσ.symm)⟩⟩
  -- Over the principal ideal domain `A i`, the finite projective factors are free.
  have : Module.Free (A i) (A i ⊗[R] V) := Module.free_of_finite_type_torsion_free'
  have : Module.Free (A i) (A i ⊗[R] W) := Module.free_of_finite_type_torsion_free'
  exact nonempty_equiv_of_nonempty_equiv_baseChange_residueField (hA i) (fun m _ ↦ (key m).1)
    fun m _ ↦ (key m).2

end Pi

end Representation
