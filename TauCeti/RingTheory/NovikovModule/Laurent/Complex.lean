/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Periodic.Unfold
public import TauCeti.RingTheory.NovikovModule.FinsuppKernel.Complex
public import TauCeti.RingTheory.NovikovModule.Specialization

import TauCeti.Algebra.Torsor.Sigma

/-!
# The finite Laurent complex as the unfolding of its cyclic specialization

For the Laurent kernels of the finite Laurent model, on generators `Σ i, P i` with each `P i` a
torsor under a group `H` of periods, the integer-graded complex of finite combinations of a Laurent
differential (`TauCeti.NovikovModule.finsuppKernelComplex`) is the *finite Laurent complex*. In it a
generator `p` and its translates `g +ᵥ p` are distinct generators, of degrees `d p` and `φ g + d p`
when translating by a period `g` shifts degrees by `φ g`. Its cyclic specialization `t ↦ 1`
(`TauCeti.NovikovModule.cyclicComplex`) identifies them and is graded modulo `n`. Suppose that
`φ : H →+ ℤ` is injective with image `nℤ`. Then each orbit `P i` meets the degree `m` exactly when
its degree modulo `n` is `m` modulo `n`, and then in exactly one generator
(`TauCeti.NovikovModule.existsUnique_degree_eq`). So the finite Laurent complex is the unfolding
of the cyclic complex along the integers (`TauCeti.NovikovModule.finsuppKernelComplexIsoUnfold`),
and its homology in degree `m` is the homology of the cyclic complex in degree `m` modulo `n`
(`TauCeti.NovikovModule.finsuppKernelComplexHomologyIso`).

In capped Hamiltonian Floer theory on a positively monotone target, the generators are the capped
contractible periodic orbits, `H` is the period group, `φ` is twice the first Chern number and `n`
is twice the minimal Chern number. The Floer differential, continuation maps, PSS maps and their
homotopies are Laurent kernels, and the finite Laurent complex is the integer-graded Floer complex
of finite combinations of capped orbits, as a complex of `R`-modules, before completion and before
the specialization `t ↦ 1`.

## Main definitions

* `TauCeti.NovikovModule.degreeEquivOrbitDegree`: the generators of degree `m` correspond to the
  orbits of degree `m` modulo `n`.
* `TauCeti.NovikovModule.finsuppKernelComplexIsoUnfold`: the finite Laurent complex is the
  unfolding of its cyclic specialization.

## Main results

* `TauCeti.NovikovModule.existsUnique_degree_eq`: an orbit meets a degree congruent to its degree
  modulo `n` in exactly one generator.
* `TauCeti.NovikovModule.finsuppKernelComplexHomologyIso`: the homology of the finite Laurent
  complex in degree `m` is the homology of the cyclic complex in degree `m` modulo `n`.

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*,
  IAS/Park City Math. Ser. 7 (1999), 143–229.
-/

public section

noncomputable section

open Function CategoryTheory

namespace TauCeti

namespace NovikovModule

section Unfold

variable {H ι : Type*} [AddGroup H] {P : ι → Type*} [∀ i, AddTorsor H (P i)] {n : ℕ}
  {φ : H →+ ℤ} {d : (Σ i, P i) → ℤ}

/-- If translating by a period `g` shifts the degrees by `φ g`, a multiple of `n`, then the
degrees read modulo `n` are invariant under the periods. -/
theorem intCast_apply_vadd (hφn : φ.range ≤ AddSubgroup.zmultiples (n : ℤ))
    (hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = φ g + d ⟨i, p⟩) (i : ι) (g : H) (p : P i) :
    ((d ⟨i, g +ᵥ p⟩ : ℤ) : ZMod n) = d ⟨i, p⟩ := by
  have hg : (n : ℤ) ∣ φ g := Int.mem_zmultiples_iff.1 (hφn (AddMonoidHom.mem_range.2 ⟨g, rfl⟩))
  rw [hd, Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 hg, zero_add]

/-- The degree modulo `n` of the orbit of a generator is the degree of the generator modulo `n`,
when translating by periods shifts degrees by multiples of `n`. -/
theorem orbitDegree_intCast_fst (hφn : φ.range ≤ AddSubgroup.zmultiples (n : ℤ))
    (hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = φ g + d ⟨i, p⟩) (p : Σ i, P i) :
    orbitDegree (fun p ↦ (d p : ZMod n)) p.fst = d p :=
  orbitDegree_apply (intCast_apply_vadd hφn hd) p.snd

/-- **One generator in each degree of an orbit.** If translating by a period `g` shifts the
degrees by `φ g`, for an injective `φ : H →+ ℤ` with image `nℤ`, then an orbit meets the degree
`m` in exactly one generator when its degree modulo `n` is `m` modulo `n`. -/
theorem existsUnique_degree_eq (hφ : Injective φ) (hφn : φ.range = AddSubgroup.zmultiples (n : ℤ))
    (hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = φ g + d ⟨i, p⟩) {i : ι} {m : ℤ}
    (hm : orbitDegree (fun p ↦ (d p : ZMod n)) i = m) : ∃! p : P i, d ⟨i, p⟩ = m := by
  set p₀ := Classical.arbitrary (P i)
  obtain ⟨g, hg⟩ : m - d ⟨i, p₀⟩ ∈ φ.range :=
    hφn ▸ Int.mem_zmultiples_iff.2 ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1
      ((orbitDegree_intCast_fst hφn.le hd ⟨i, p₀⟩).symm.trans hm))
  have hgp : d ⟨i, g +ᵥ p₀⟩ = m := by rw [hd, hg, sub_add_cancel]
  exact ⟨g +ᵥ p₀, hgp, fun q hq ↦ TauCeti.AddTorsor.injective_of_forall_vadd_eq_add
    (d := fun x ↦ d ⟨i, x⟩) (hd i) hφ (hq.trans hgp.symm)⟩

/-- The generators of degree `m` correspond to the orbits whose degree is `m` modulo `n`, when
translating by a period `g` shifts degrees by `φ g` for an injective `φ : H →+ ℤ` with image
`nℤ`: a generator goes to its orbit, and an orbit to its unique generator of degree `m`
(`TauCeti.NovikovModule.existsUnique_degree_eq`). -/
def degreeEquivOrbitDegree (hφ : Injective φ) (hφn : φ.range = AddSubgroup.zmultiples (n : ℤ))
    (hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = φ g + d ⟨i, p⟩) (m : ℤ) :
    ({p | d p = m} : Set (Σ i, P i)) ≃ {i // orbitDegree (fun p ↦ (d p : ZMod n)) i = m} where
  toFun p :=
    ⟨p.val.fst, (orbitDegree_intCast_fst hφn.le hd p.val).trans (congrArg Int.cast p.property)⟩
  invFun i := ⟨⟨i.val, (existsUnique_degree_eq hφ hφn hd i.property).exists.choose⟩,
    (existsUnique_degree_eq hφ hφn hd i.property).exists.choose_spec⟩
  left_inv p := by
    have hu := existsUnique_degree_eq hφ hφn hd
      ((orbitDegree_intCast_fst hφn.le hd p.val).trans (congrArg Int.cast p.property))
    exact Subtype.ext (Sigma.ext rfl (heq_of_eq (hu.unique hu.exists.choose_spec p.property)))
  right_inv _ := rfl

variable {hφ : Injective φ} {hφn : φ.range = AddSubgroup.zmultiples (n : ℤ)}
  {hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = φ g + d ⟨i, p⟩}

/-- A generator of degree `m` goes to its orbit. -/
@[simp]
theorem coe_degreeEquivOrbitDegree_apply {m : ℤ} (p : ({p | d p = m} : Set (Σ i, P i))) :
    (degreeEquivOrbitDegree hφ hφn hd m p : ι) = p.val.fst :=
  (rfl)

/-- The generator of degree `m` of an orbit lies in that orbit and has degree `m`. -/
@[simp]
theorem fst_degreeEquivOrbitDegree_symm_apply {m : ℤ}
    (i : {i // orbitDegree (fun p ↦ (d p : ZMod n)) i = m}) :
    ((degreeEquivOrbitDegree hφ hφn hd m).symm i : Σ i, P i).fst = i.val :=
  (rfl)

/-- The cyclic matrix of a kernel of degree `1` on an orbit of degree `m` and an orbit of degree
`m + 1` is its coefficient on their generators of degrees `m` and `m + 1`. -/
theorem cyclicMatrix_eq_apply_degreeEquivOrbitDegree_symm {R : Type*} [AddCommMonoid R]
    {δ : (Σ i, P i) → (Σ i, P i) → R} (hδ : IsLaurentKernel d d 1 δ) {m : ℤ}
    (i : {i // orbitDegree (fun p ↦ (d p : ZMod n)) i = m})
    (k : {k // orbitDegree (fun p ↦ (d p : ZMod n)) k = (m + 1 : ℤ)}) :
    cyclicMatrix δ i.val k.val = δ ((degreeEquivOrbitDegree hφ hφn hd m).symm i)
      ((degreeEquivOrbitDegree hφ hφn hd (m + 1)).symm k) := by
  set p := (degreeEquivOrbitDegree hφ hφn hd m).symm i
  set q := (degreeEquivOrbitDegree hφ hφn hd (m + 1)).symm k
  -- The orbits of `p` and `q` are `i` and `k` by definition
  -- (`fst_degreeEquivOrbitDegree_symm_apply` is `rfl`), so their points in these orbits are
  -- elements of `P i.val` and `P k.val`, and `δ p q` is `δ ⟨i.val, p.snd⟩ ⟨k.val, q.snd⟩`.
  rw [cyclicMatrix_apply hδ.apply_vadd_vadd (show P i.val from (p : Σ i, P i).snd),
    orbitSum_apply]
  refine (finsum_eq_single _ (show P k.val from (q : Σ i, P i).snd) fun r hr ↦ ?_).trans rfl
  by_contra hne
  have hr' : d ⟨k.val, r⟩ = m + 1 := (hδ.degree_eq _ _ hne).trans (congrArg (· + 1) p.property)
  exact hr ((existsUnique_degree_eq hφ hφn hd k.property).unique hr' q.property)

/-- A sum over the generators of a function vanishing outside the degree `m` is the sum over the
orbits of degree `m` modulo `n` of its values at their generators of degree `m`. -/
theorem finsum_eq_sum_degreeEquivOrbitDegree_symm [Fintype ι] {M : Type*} [AddCommMonoid M]
    {m : ℤ} {f : (Σ i, P i) → M} (hf : support f ⊆ {p | d p = m}) :
    ∑ᶠ p, f p = ∑ i, f ((degreeEquivOrbitDegree hφ hφn hd m).symm i) := by
  rw [← finsum_eq_sum_of_fintype,
    finsum_comp_equiv (degreeEquivOrbitDegree hφ hφn hd m).symm (f := fun p ↦ f p),
    finsum_set_coe_eq_finsum_mem, finsum_mem_def, Set.indicator_eq_self.2 hf]

end Unfold

section UnfoldIso

universe u v

variable {R : Type u} [CommRing R] {H : Type*} [AddGroup H] {ι : Type v} [Fintype ι]
  {P : ι → Type v} [∀ i, AddTorsor H (P i)] {n : ℕ} {φ : H →+ ℤ} {d : (Σ i, P i) → ℤ}
  (hφ : Injective φ) (hφn : φ.range = AddSubgroup.zmultiples (n : ℤ))
  (hd : ∀ i (g : H) (p : P i), d ⟨i, g +ᵥ p⟩ = φ g + d ⟨i, p⟩)
  {δ : (Σ i, P i) → (Σ i, P i) → R} (hδ : IsLaurentKernel d d 1 δ)
  (hδδ : ∀ p q, kernelComp δ δ p q = 0)

/-- The term of degree `m` of the finite Laurent complex is the term of degree `m` modulo `n` of
its cyclic specialization: the generator of degree `m` of an orbit goes to that orbit. -/
private def finsuppKernelComplexXEquivCyclic (m : ℤ) :
    (finsuppKernelComplex R d δ hδ.finite_support hδ.degree_eq hδδ).X m ≃ₗ[R]
      (cyclicComplex R (fun p ↦ (d p : ZMod n)) (intCast_apply_vadd hφn.le hd) δ
        (hδ.intCast Int.cast_one) hδδ).X (m : ZMod n) :=
  finsuppKernelComplexXEquiv R d δ hδ.finite_support hδ.degree_eq hδδ m ≪≫ₗ
    Finsupp.supportedEquivFinsupp _ ≪≫ₗ
    Finsupp.domLCongr (degreeEquivOrbitDegree hφ hφn hd m) ≪≫ₗ
    Finsupp.linearEquivFunOnFinite R R _ ≪≫ₗ
    (cyclicComplexBasis R _ (intCast_apply_vadd hφn.le hd) δ (hδ.intCast Int.cast_one) hδδ
      (m : ZMod n)).equivFun.symm

/-- The coordinate of the image of `x` on the orbit `i` is the coefficient of `x` on the generator
of degree `m` of `i`. -/
private theorem cyclicComplexBasis_repr_finsuppKernelComplexXEquivCyclic (m : ℤ)
    (x : (finsuppKernelComplex R d δ hδ.finite_support hδ.degree_eq hδδ).X m)
    (i : {i // orbitDegree (fun p ↦ (d p : ZMod n)) i = (m : ZMod n)}) :
    (cyclicComplexBasis R _ (intCast_apply_vadd hφn.le hd) δ (hδ.intCast Int.cast_one) hδδ
      (m : ZMod n)).repr (finsuppKernelComplexXEquivCyclic hφ hφn hd hδ hδδ m x) i =
      (finsuppKernelComplexXEquiv R d δ hδ.finite_support hδ.degree_eq hδδ m x : (Σ i, P i) →₀ R)
        ((degreeEquivOrbitDegree hφ hφn hd m).symm i) := by
  simp only [finsuppKernelComplexXEquivCyclic, LinearEquiv.trans_apply,
    Module.Basis.equivFun_symm_apply, Module.Basis.repr_sum_self,
    Finsupp.linearEquivFunOnFinite_apply, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply,
    Finsupp.supportedEquivFinsupp_apply_apply]

/-- **The finite Laurent complex is the unfolding of its cyclic specialization.** Let translation
by a period `g` shift the integer degrees of the generators by `φ g`, for an injective
`φ : H →+ ℤ` with image `nℤ`, and let `δ` be a Laurent differential. Then the integer-graded
complex of finite combinations of `δ` is isomorphic to the unfolding along the integers of its
cyclic complex, graded modulo `n`: in degree `m` the generator of degree `m` of an orbit goes to
that orbit. -/
def finsuppKernelComplexIsoUnfold :
    finsuppKernelComplex R d δ hδ.finite_support hδ.degree_eq hδδ ≅
      (PeriodicComplex.unfoldFunctor (ModuleCat.{max u v} R) n).obj
        (cyclicComplex R (fun p ↦ (d p : ZMod n)) (intCast_apply_vadd hφn.le hd) δ
          (hδ.intCast Int.cast_one) hδδ) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m ↦ (finsuppKernelComplexXEquivCyclic hφ hφn hd hδ hδδ m).toModuleIso)
    fun i j (hij : i + 1 = j) ↦ by
      subst hij
      ext x : 2
      rw [PeriodicComplex.unfoldFunctor_obj_d]
      refine (cyclicComplexBasis R (fun p ↦ (d p : ZMod n)) (intCast_apply_vadd hφn.le hd) δ
        (hδ.intCast Int.cast_one) hδδ ((i + 1 : ℤ) : ZMod n)).repr.injective
        (Finsupp.ext fun k ↦ ?_)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
      rw [cyclicComplexBasis_repr_finsuppKernelComplexXEquivCyclic,
        finsuppKernelComplexXEquiv_d rfl, finsuppKernelMap_apply,
        ← (cyclicComplexBasis R (fun p ↦ (d p : ZMod n)) (intCast_apply_vadd hφn.le hd) δ
          (hδ.intCast Int.cast_one) hδδ (i : ZMod n)).sum_repr
          (finsuppKernelComplexXEquivCyclic hφ hφn hd hδ hδδ i x)]
      simp only [map_sum, map_smul]
      rw [Finsupp.finsetSum_apply,
        finsum_eq_sum_degreeEquivOrbitDegree_symm (hφ := hφ) (hφn := hφn) (hd := hd) fun p hp ↦
        by_contra fun h ↦ hp (by
          rw [(Finsupp.mem_supported' _ _).1
            (finsuppKernelComplexXEquiv R d δ hδ.finite_support hδ.degree_eq hδδ i x).property p h,
            zero_mul])]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.smul_apply, smul_eq_mul, cyclicComplexBasis_repr_finsuppKernelComplexXEquivCyclic,
        ← cyclicMatrix_eq_apply_degreeEquivOrbitDegree_symm hδ]
      exact congrArg (_ * ·) (cyclicComplexBasis_repr_cyclicComplex_d_basis _ _ j k)

/-- In degree `m`, the isomorphism with the unfolded cyclic complex sends a combination of
generators of degree `m` to the combination of their orbits: its coordinate on the orbit `i` is
the coefficient of the generator of degree `m` of `i`. -/
@[simp]
theorem cyclicComplexBasis_repr_finsuppKernelComplexIsoUnfold_hom_f (m : ℤ)
    (x : (finsuppKernelComplex R d δ hδ.finite_support hδ.degree_eq hδδ).X m)
    (i : {i // orbitDegree (fun p ↦ (d p : ZMod n)) i = (m : ZMod n)}) :
    (cyclicComplexBasis R _ (intCast_apply_vadd hφn.le hd) δ (hδ.intCast Int.cast_one) hδδ
      (m : ZMod n)).repr (((finsuppKernelComplexIsoUnfold hφ hφn hd hδ hδδ).hom.f m).hom x) i =
      (finsuppKernelComplexXEquiv R d δ hδ.finite_support hδ.degree_eq hδδ m x : (Σ i, P i) →₀ R)
        ((degreeEquivOrbitDegree hφ hφn hd m).symm i) :=
  cyclicComplexBasis_repr_finsuppKernelComplexXEquivCyclic hφ hφn hd hδ hδδ m x i

/-- In degree `m`, the inverse of the isomorphism with the unfolded cyclic complex sends the basis
vector of an orbit `i` to the generator of degree `m` of `i`. -/
@[simp]
theorem finsuppKernelComplexXEquiv_finsuppKernelComplexIsoUnfold_inv_f_cyclicComplexBasis (m : ℤ)
    (i : {i // orbitDegree (fun p ↦ (d p : ZMod n)) i = (m : ZMod n)}) :
    (finsuppKernelComplexXEquiv R d δ hδ.finite_support hδ.degree_eq hδδ m
      (((finsuppKernelComplexIsoUnfold hφ hφn hd hδ hδδ).inv.f m).hom
        (cyclicComplexBasis R _ (intCast_apply_vadd hφn.le hd) δ (hδ.intCast Int.cast_one) hδδ
          (m : ZMod n) i)) : (Σ i, P i) →₀ R) =
      Finsupp.single ((degreeEquivOrbitDegree hφ hφn hd m).symm i : Σ i, P i) 1 := by
  simp [finsuppKernelComplexIsoUnfold, finsuppKernelComplexXEquivCyclic]

/-- **The homology of the finite Laurent complex is cyclic homology.** Under the hypotheses of
`TauCeti.NovikovModule.finsuppKernelComplexIsoUnfold`, the homology of the finite Laurent complex
in degree `m` is the homology of its cyclic specialization in degree `m` modulo `n`. -/
def finsuppKernelComplexHomologyIso (m : ℤ) :
    (finsuppKernelComplex R d δ hδ.finite_support hδ.degree_eq hδδ).homology m ≅
      (cyclicComplex R (fun p ↦ (d p : ZMod n)) (intCast_apply_vadd hφn.le hd) δ
        (hδ.intCast Int.cast_one) hδδ).homology (m : ZMod n) :=
  (HomologicalComplex.homologyFunctor _ _ m).mapIso
      (finsuppKernelComplexIsoUnfold hφ hφn hd hδ hδδ) ≪≫
    (PeriodicComplex.unfoldHomologyIso (ModuleCat.{max u v} R) n m).app _

end UnfoldIso

end NovikovModule

end TauCeti
