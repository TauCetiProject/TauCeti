/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import TauCeti.Algebra.Module.Submodule.Pointwise
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Gluing
public import TauCeti.RingTheory.IntegralOrder.Basic
public import TauCeti.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Subalgebra.Pointwise
import TauCeti.Algebra.Module.Lattice
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Finite ideles of an order and the lattices they define

Let `A` be a Dedekind domain with fraction field `F`, let `B` be an `F`-algebra (not necessarily
commutative), and let `Λ` be an `A`-subalgebra of `B` spanning `B` over `F`, for instance an
`A`-order in `B`. For a height-one prime `v` of `A` write `𝒪_v` for the ring of integers of the
completion `F_v`. We take `B_v = 𝒪_v ⊗[A] B` as the completion of `B` at `v`: since every nonzero
element of `A` acts invertibly on `B`, it is canonically `F_v ⊗[F] B`. The completion of `Λ` is
its image `Λ_v = 𝒪_v Λ` in `B_v`, the `𝒪_v`-subalgebra `Subalgebra.baseChange 𝒪_v Λ`.

The finite idele group `J_f(Λ)` is the restricted product of the unit groups `B_vˣ` with respect
to the unit groups `Λ_vˣ`, and `U_f(Λ) ⊆ J_f(Λ)` is the subgroup of ideles with every component
in `Λ_vˣ`. Units of `B` map diagonally to `J_f(Λ)`.

To a finite idele `α` we attach the `A`-submodule `I(α) = B ∩ ∏_v α_v Λ_v` of `B`
(`TauCeti.OrderIdeles.lattice`), a right `Λ`-module glued from the local lattices `α_v Λ_v` with
`TauCeti.glueCompletions`. Since `Λ` spans `B`, `I(α)` spans `B` over `F`, its completion at every
`v` is exactly `α_v Λ_v`, `I(α) = I(β)` exactly when `α U_f(Λ) = β U_f(Λ)`, and left multiplication
by a unit `b` of `B` carries `I(α)` onto `I(bα)`. The identity idele recovers `Λ`.
Whenever `Λ` is an order, every `I(α)` is finitely generated over `A` and hence a
full `A`-lattice in `B`. Restricted ideles thus act on full lattices by prescribing all their
completions; this is the input for describing locally free lattices over an order by idele double
cosets.
The local lattices `α_v Λ_v` are pointwise translates `α_v • Λ_v` of submodules.

Left `Λ`-lattices are obtained by applying the construction to `Λᵒᵖ ⊆ Bᵐᵒᵖ`: a right
`Λᵒᵖ`-lattice in `Bᵐᵒᵖ` is the same as a left `Λ`-lattice in `B`, with the same `A`-module
structure. For a finite idele `α` of `Λᵒᵖ`, the left lattice `TauCeti.OrderIdeles.leftLattice`
is `I(α)` read in `B`; left multiplication by `Λ` preserves it and principal ideles of `Bᵐᵒᵖ`
act on it by right multiplication.

When `F = K` is a number field and `A = 𝓞_K`, the full idele group `J(Λ)` adjoins the archimedean
factors: it is the product of `∏_{v ∣ ∞} (K_v ⊗[K] B)ˣ` with `J_f(Λ)`, and its unit subgroup
`U(Λ)` is all of `(K_v ⊗[K] B)ˣ` at every infinite place. The lattice of a full idele is that of
its finite part, so `U(Λ)` is exactly the stabiliser of the lattices: `I(α) = I(β)` if and only if
`α U(Λ) = β U(Λ)`.

## Main definitions

* `TauCeti.OrderIdeles.FiniteIdeles F Λ`: the finite idele group `J_f(Λ)`.
* `TauCeti.OrderIdeles.unitIdeles F Λ`: the subgroup `U_f(Λ)` of unit ideles.
* `TauCeti.OrderIdeles.principal F Λ hΛ`: the diagonal map `Bˣ →* J_f(Λ)`.
* `TauCeti.OrderIdeles.lattice F Λ α`: the lattice `I(α) = B ∩ ∏_v α_v Λ_v`.
* `TauCeti.OrderIdeles.leftLattice F Λ α`: the left `Λ`-lattice of a finite idele `α` of `Λᵒᵖ`.
* `TauCeti.OrderIdeles.Ideles K Λ`: the idele group `J(Λ)` over a number field `K`, with its unit
  subgroup `TauCeti.OrderIdeles.Ideles.unitIdeles K Λ` and principal ideles
  `TauCeti.OrderIdeles.Ideles.principal K Λ hΛ`.

## Main results

* `TauCeti.OrderIdeles.baseChange_lattice`: the completion of `I(α)` at `v` is `α_v Λ_v`.
* `TauCeti.OrderIdeles.lattice_eq_lattice_iff`: `I(α) = I(β)` if and only if `α⁻¹ β ∈ U_f(Λ)`.
* `TauCeti.OrderIdeles.exists_lattice_eq_of_baseChange_eq_smul`: a submodule with completions
  `β_v Λ_v`, equal to `Λ_v` at almost every `v`, is `I(α)` for some finite idele `α`.
* `TauCeti.OrderIdeles.lattice_principal_mul`: `I(bα) = b I(α)` for a unit `b` of `B`.
* `TauCeti.OrderIdeles.lattice_one`: `I(1) = Λ` when `A` is not a field.
* `TauCeti.OrderIdeles.lattice_one_of_span`: `I(1) = Λ` whenever `Λ` spans `B` over `F`.
* `TauCeti.OrderIdeles.lattice_mul`: `I(αβ) = I(α) I(β)` when `B` is commutative and `Λ` spans it.
* `TauCeti.OrderIdeles.lattice_mulSingle_principal`: an idele equal to a unit `b` of `B` at one
  place and to `1` elsewhere has lattice `b Λ`, provided `b` is a unit of `Λ_v` at every other
  place.
* `TauCeti.OrderIdeles.mul_mem_lattice`: `I(α)` is a right `Λ`-module.
* `TauCeti.OrderIdeles.isFullLattice_lattice`: when `Λ` is an order, `I(α)` is a full
  `A`-lattice in `B`.
* `TauCeti.OrderIdeles.map_op_leftLattice`: the left lattice of `α`, carried to `Bᵐᵒᵖ`, is the
  right `Λᵒᵖ`-lattice `I(α)`.
* `TauCeti.OrderIdeles.mul_mem_leftLattice`, `TauCeti.OrderIdeles.isFullLattice_leftLattice`: it
  is a left `Λ`-module, and a full `A`-lattice when `Λ` is an order.
* `TauCeti.OrderIdeles.leftLattice_eq_leftLattice_iff`,
  `TauCeti.OrderIdeles.leftLattice_principal_mul`: unit and principal change for left lattices.
* `TauCeti.OrderIdeles.Ideles.lattice_eq_lattice_iff`: for full ideles, `I(α) = I(β)` if and only if
  `α⁻¹ β ∈ U(Λ)`.
* `TauCeti.OrderIdeles.Ideles.lattice_principal_mul`: `I(bα) = b I(α)` for full ideles.

## References

* A. Fröhlich, *Locally free modules over arithmetic orders*, J. Reine Angew. Math. 274/275
  (1975), 112–138, §2, (2.2), and §5.
* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer, 2021,
  Chapter 9 (the local–global dictionary for lattices).
-/

public section

open TensorProduct IsDedekindDomain Submodule
open scoped RestrictedProduct Pointwise

namespace TauCeti.OrderIdeles

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
  {B : Type*} [Ring B] [Algebra A B] (Λ : Subalgebra A B)

/-- The **finite idele group** `J_f(Λ)` of `B` relative to `Λ`: the restricted product of the
unit groups `(𝒪_v ⊗[A] B)ˣ` with respect to the unit groups of the completions `Λ_v`. -/
abbrev FiniteIdeles : Type _ :=
  Πʳ v : HeightOneSpectrum A,
    [(v.adicCompletionIntegers F ⊗[A] B)ˣ,
      (Λ.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units]

/-- In a commutative algebra the finite idele group is commutative, so every subgroup is normal. -/
instance {E : Type*} [CommRing E] [Algebra A E] {S : Subalgebra A E} :
    IsMulCommutative (FiniteIdeles F S) :=
  -- Inference sees the restricted product's own multiplication instead of `CommMagma.toMul`.
  @CommMagma.to_isCommutative (FiniteIdeles F S) inferInstance

/-- The subgroup `U_f(Λ)` of **unit ideles**: the finite ideles with every component a unit of
`Λ_v`. -/
def unitIdeles : Subgroup (FiniteIdeles F Λ) where
  carrier := {α | ∀ v, α v ∈ (Λ.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units}
  mul_mem' hα hβ v := mul_mem (hα v) (hβ v)
  one_mem' _ := one_mem _
  inv_mem' hα v := inv_mem (hα v)

variable {F Λ}

@[simp]
theorem mem_unitIdeles {α : FiniteIdeles F Λ} :
    α ∈ unitIdeles F Λ ↔ ∀ v, α v ∈ (Λ.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units :=
  Iff.rfl

variable (F Λ) in
/-- The **lattice of a finite idele**: `I(α) = B ∩ ∏_v α_v Λ_v`, the elements of `B` whose image
in `𝒪_v ⊗[A] B` lies in `α_v Λ_v` for every `v`. -/
noncomputable def lattice (α : FiniteIdeles F Λ) : Submodule A B :=
  glueCompletions F fun v ↦ α v • Subalgebra.toSubmodule (Λ.baseChange (v.adicCompletionIntegers F))

@[simp]
theorem mem_lattice_iff {α : FiniteIdeles F Λ} {x : B} :
    x ∈ lattice F Λ α ↔
      ∀ v : HeightOneSpectrum A, ↑(α v)⁻¹ * ((1 : v.adicCompletionIntegers F) ⊗ₜ[A] x) ∈
        Λ.baseChange (v.adicCompletionIntegers F) := by
  simp only [lattice, mem_glueCompletions]
  exact forall_congr' fun v ↦ Submodule.mem_pointwise_smul_iff_inv_smul_mem (g := α v)

/-- **`I(α)` is a right `Λ`-module.** -/
theorem mul_mem_lattice {α : FiniteIdeles F Λ} {x y : B} (hx : x ∈ lattice F Λ α) (hy : y ∈ Λ) :
    x * y ∈ lattice F Λ α := by
  rw [mem_lattice_iff] at hx ⊢
  intro v
  have := mul_mem (hx v) (Subalgebra.tmul_mem_baseChange hy 1)
  rwa [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one] at this

/-- If `A` is a field, it has no height-one primes and every idele lattice is all of `B`. -/
theorem lattice_eq_top_of_isField (hA : IsField A) (γ : FiniteIdeles F Λ) :
    lattice F Λ γ = ⊤ := by
  have : IsEmpty (HeightOneSpectrum A) :=
    ⟨fun v ↦ Ring.not_isField_of_ne_of_ne v.ne_bot v.isPrime.ne_top hA⟩
  ext x
  simp [mem_lattice_iff]

/-- **The identity idele gives `Λ`** when `A` is not a field. -/
@[simp]
theorem lattice_one (hA : ¬IsField A) : lattice F Λ 1 = Subalgebra.toSubmodule Λ := by
  conv_rhs => rw [← glueCompletions_baseChange (K := F) hA (Subalgebra.toSubmodule Λ)]
  ext x
  simp [mem_lattice_iff, mem_glueCompletions, ← Subalgebra.toSubmodule_baseChange]

variable [Algebra F B] [IsScalarTower A F B]

/-- If `A` is a field, every idele lattice equals every `A`-submodule spanning `B` over `F`: both
are all of `B`, the latter because `F = A`. -/
theorem lattice_eq_of_isField (hA : IsField A) {M : Submodule A B} (hM : span F (M : Set B) = ⊤)
    (γ : FiniteIdeles F Λ) : lattice F Λ γ = M := by
  have hs := (IsFractionRing.surjective_iff_isField (R := A) (K := F)).mpr hA
  have ht := restrictScalars_span A F hs (M : Set B)
  rw [span_eq, hM, restrictScalars_top] at ht
  rw [lattice_eq_top_of_isField hA, ht]

/-- The identity idele recovers any subalgebra spanning `B` over `F`, even if `A` is a field. -/
theorem lattice_one_of_span (hΛ : span F (Λ : Set B) = ⊤) :
    lattice F Λ 1 = Λ.toSubmodule := by
  by_cases hA : IsField A
  · exact lattice_eq_of_isField hA hΛ 1
  exact lattice_one hA

variable (F Λ) in
/-- The **principal ideles**: a unit `b` of `B` has components `1 ⊗ₜ b`, which are units of `Λ_v`
for all but finitely many `v` when `Λ` spans `B`. -/
noncomputable def principal (hΛ : span F (Λ : Set B) = ⊤) : Bˣ →* FiniteIdeles F Λ where
  toFun b := .mk (fun v ↦ Units.map (Algebra.TensorProduct.includeRight :
      B →ₐ[A] v.adicCompletionIntegers F ⊗[A] B).toMonoidHom b) <| by
    filter_upwards [eventually_one_tmul_mem_baseChange (N := Subalgebra.toSubmodule Λ) hΛ (b : B),
      eventually_one_tmul_mem_baseChange (N := Subalgebra.toSubmodule Λ) hΛ (↑b⁻¹ : B)]
      with v h₁ h₂
    exact ⟨h₁, h₂⟩
  map_one' := RestrictedProduct.ext _ _ fun _ ↦ Units.ext (by simp)
  map_mul' _ _ := RestrictedProduct.ext _ _ fun _ ↦ Units.ext (by simp)

@[simp]
theorem coe_principal_apply (hΛ : span F (Λ : Set B) = ⊤) (b : Bˣ) (v : HeightOneSpectrum A) :
    ((principal F Λ hΛ b v : (v.adicCompletionIntegers F ⊗[A] B)ˣ) :
      v.adicCompletionIntegers F ⊗[A] B) = 1 ⊗ₜ (b : B) :=
  (rfl)

/-- A single nonzero `a ∈ A` makes `a • α_v⁻¹` integral at every `v`. -/
theorem exists_ne_zero_forall_smul_inv_mem_baseChange (hΛ : span F (Λ : Set B) = ⊤)
    (α : FiniteIdeles F Λ) :
    ∃ a : A, a ≠ 0 ∧
      ∀ v, a • (↑(α v)⁻¹ : v.adicCompletionIntegers F ⊗[A] B) ∈
        Λ.baseChange (v.adicCompletionIntegers F) := by
  classical
  -- Off a finite set `S` of places the components are units of `Λ_v`; take the product of
  -- denominators of `α_v⁻¹` over `S`.
  have hS := Filter.eventually_cofinite.1 α.eventually
  set S := hS.toFinset
  choose c hc0 hc using fun v ↦
    (Subalgebra.toSubmodule Λ).exists_ne_zero_smul_mem_baseChange F hΛ
      (↑(α v)⁻¹ : v.adicCompletionIntegers F ⊗[A] B)
  refine ⟨∏ v ∈ S, c v, Finset.prod_ne_zero_iff.2 fun v _ ↦ hc0 v, fun v ↦ ?_⟩
  by_cases hv : v ∈ S
  · rw [← Finset.mul_prod_erase S c hv, mul_comm, mul_smul]
    exact (Λ.baseChange _).toSubmodule.smul_of_tower_mem _ (hc v)
  · refine (Λ.baseChange _).toSubmodule.smul_of_tower_mem _ ?_
    have : α v ∈ (Λ.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units := by
      simpa [S] using hv
    exact this.2

/-- `I(α)` spans `B` over `F`. -/
theorem span_lattice (hΛ : span F (Λ : Set B) = ⊤) (α : FiniteIdeles F Λ) :
    span F (lattice F Λ α : Set B) = ⊤ := by
  obtain ⟨a, ha, hav⟩ := exists_ne_zero_forall_smul_inv_mem_baseChange hΛ α
  have ha' : algebraMap A F a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A F)).2 ha
  refine eq_top_iff.2 (hΛ.ge.trans (span_le.2 fun x hx ↦ ?_))
  -- `a • x ∈ I(α)`, and `x = a⁻¹ • (a • x)`.
  have hmem : a • x ∈ lattice F Λ α := by
    refine mem_lattice_iff.2 fun v ↦ ?_
    have := mul_mem (hav v) (Subalgebra.tmul_mem_baseChange hx 1)
    rwa [smul_mul_assoc, ← mul_smul_comm, ← tmul_smul] at this
  rw [← algebraMap_smul F a x] at hmem
  exact (smul_mem_iff _ ha').1 (subset_span (R := F) hmem)

/-- **The completions of `I(α)`.** The completion of `I(α)` at every `v` is `α_v Λ_v`. -/
theorem baseChange_lattice (hΛ : span F (Λ : Set B) = ⊤) (α : FiniteIdeles F Λ)
    (v : HeightOneSpectrum A) :
    (lattice F Λ α).baseChange (v.adicCompletionIntegers F) =
      α v • Subalgebra.toSubmodule (Λ.baseChange (v.adicCompletionIntegers F)) :=
  baseChange_glueCompletions (span_lattice hΛ α) v

/-- **Unit change.** `I(α) = I(β)` exactly when `α U_f(Λ) = β U_f(Λ)`, that is, when
`α⁻¹ β` is a unit idele. -/
theorem lattice_eq_lattice_iff (hΛ : span F (Λ : Set B) = ⊤) {α β : FiniteIdeles F Λ} :
    lattice F Λ α = lattice F Λ β ↔ α⁻¹ * β ∈ unitIdeles F Λ := by
  simp only [mem_unitIdeles, RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
    ← Subalgebra.smul_toSubmodule_eq_smul_toSubmodule_iff]
  refine ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · rw [← baseChange_lattice hΛ, ← baseChange_lattice hΛ, h]
  · simp only [lattice, h]

omit [Algebra F B] [IsScalarTower A F B] in
/-- **Gluing local generators.** Suppose `A` is not a field. If the completion of a submodule `M`
of `B` is `β_v Λ_v` for a unit `β_v` of `B_v` at every `v`, and is `Λ_v` at almost every `v`, then
`M` is the lattice `I(α)` of some finite idele `α`. -/
theorem exists_lattice_eq_of_baseChange_eq_smul (hA : ¬IsField A) {M : Submodule A B}
    (hM : ∀ v : HeightOneSpectrum A, ∃ β : (v.adicCompletionIntegers F ⊗[A] B)ˣ,
      M.baseChange (v.adicCompletionIntegers F) =
        β • Subalgebra.toSubmodule (Λ.baseChange (v.adicCompletionIntegers F)))
    (h : ∀ᶠ v : HeightOneSpectrum A in Filter.cofinite,
      M.baseChange (v.adicCompletionIntegers F) =
        Subalgebra.toSubmodule (Λ.baseChange (v.adicCompletionIntegers F))) :
    ∃ α, lattice F Λ α = M := by
  choose β hβ using hM
  -- Where `M_v = Λ_v`, the generator `β_v` is a unit of `Λ_v`.
  have hβu : ∀ᶠ v in Filter.cofinite,
      β v ∈ (Λ.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units := by
    filter_upwards [h] with v hv
    rw [hβ] at hv
    simpa using (Subalgebra.smul_toSubmodule_eq_smul_toSubmodule_iff
      (s := 1) (t := β v)).mp ((one_smul _ _).trans hv.symm)
  -- The glued lattice of `β` glues the completions of `M`, so it is `M`.
  refine ⟨.mk β hβu, ?_⟩
  simpa only [lattice, RestrictedProduct.mk_apply, hβ] using
    glueCompletions_baseChange (K := F) hA M

/-- **Principal change.** Left multiplication by a unit `b` of `B` carries `I(α)` onto
`I(bα)`. -/
theorem lattice_principal_mul (hΛ : span F (Λ : Set B) = ⊤) (b : Bˣ) (α : FiniteIdeles F Λ) :
    lattice F Λ (principal F Λ hΛ b * α) =
      b • lattice F Λ α := by
  ext x
  refine Iff.trans ?_ (Submodule.mem_pointwise_smul_iff_inv_smul_mem
    (N := lattice F Λ α) (g := b) (x := x)).symm
  rw [mem_lattice_iff, mem_lattice_iff]
  simp only [Units.smul_def, smul_eq_mul]
  refine forall_congr' fun v ↦ ?_
  have hb : (↑(principal F Λ hΛ b v)⁻¹ : v.adicCompletionIntegers F ⊗[A] B) = 1 ⊗ₜ ↑b⁻¹ := by
    rw [← RestrictedProduct.inv_apply, ← map_inv, coe_principal_apply]
  rw [RestrictedProduct.mul_apply, mul_inv_rev, Units.val_mul, mul_assoc, hb,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Multiplication of finite ideles induces multiplication of their intersection lattices. -/
theorem lattice_mul {E : Type*} [CommRing E] [Algebra A E] [Algebra F E] [IsScalarTower A F E]
    {Λ : Subalgebra A E} (hΛ : span F (Λ : Set E) = ⊤) (α β : FiniteIdeles F Λ) :
    lattice F Λ (α * β) = lattice F Λ α * lattice F Λ β := by
  by_cases hA : IsField A
  · simp only [lattice_eq_top_of_isField hA]
    exact (Subalgebra.isIdempotentElem_toSubmodule (⊤ : Subalgebra A E)).symm
  rw [eq_iff_forall_baseChange_adicCompletionIntegers_eq F hA]
  intro v
  simp only [baseChange_mul, baseChange_lattice hΛ, RestrictedProduct.mul_apply, Units.smul_def,
    Units.val_mul, smul_mul_smul_comm,
    (Subalgebra.isIdempotentElem_toSubmodule _).eq]

/-- **Ideles concentrated at one place.** Let `b` be a unit of `B` whose image is a unit of `Λ_v`
at every place `v ≠ w`. The idele which is `b` at `w` and `1` elsewhere has lattice `b Λ`. -/
theorem lattice_mulSingle_principal [DecidableEq (HeightOneSpectrum A)]
    (hΛ : span F (Λ : Set B) = ⊤) {w : HeightOneSpectrum A} {b : Bˣ}
    (hb : ∀ v ≠ w, principal F Λ hΛ b v ∈
      (Λ.baseChange (v.adicCompletionIntegers F)).toSubmonoid.units) :
    lattice F Λ (.mulSingle _ w (principal F Λ hΛ b w)) = b • Subalgebra.toSubmodule Λ := by
  rw [← lattice_one_of_span hΛ,
    ← lattice_principal_mul hΛ, mul_one, lattice_eq_lattice_iff hΛ]
  intro v
  rw [RestrictedProduct.mul_apply, RestrictedProduct.inv_apply]
  rcases eq_or_ne v w with rfl | hv
  · rw [RestrictedProduct.mulSingle_eq_same, inv_mul_cancel]
    exact one_mem _
  · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hv, inv_one, one_mul]
    exact hb v hv

/-- **`I(α)` is a full lattice.** When `Λ` is an `A`-order in `B`, `I(α)` is finitely generated
over `A` and spans `B` over `F`. -/
theorem isFullLattice_lattice (hΛ : IntegralOrder.IsOrder F Λ)
    (α : FiniteIdeles F Λ) : (lattice F Λ α).IsFullLattice F := by
  refine { toIsLattice := IsLattice.of_fg F ?_, span_eq_top := span_lattice hΛ.span_eq_top α }
  have hfg := (IntegralOrder.isOrder_iff_isFullLattice.1 hΛ).fg
  -- Some nonzero `a ∈ A` makes every `a • α_v` integral, so that `a • I(α) ⊆ I(1) = Λ`.
  obtain ⟨a, ha, hav⟩ := exists_ne_zero_forall_smul_inv_mem_baseChange hΛ.span_eq_top α⁻¹
  have ha' : algebraMap A F a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A F)).2 ha
  have hinj : Function.Injective (LinearMap.lsmul A B a) := by
    intro x y hxy
    rw [LinearMap.lsmul_apply, LinearMap.lsmul_apply, ← algebraMap_smul F a x,
      ← algebraMap_smul F a y] at hxy
    exact smul_right_injective B ha' hxy
  refine fg_of_fg_map_injective _ hinj (hfg.of_le ?_)
  rw [← lattice_one_of_span hΛ.span_eq_top]
  rintro _ ⟨x, hx, rfl⟩
  refine mem_lattice_iff.2 fun v ↦ ?_
  have := mul_mem (hav v) (mem_lattice_iff.1 hx v)
  simpa [smul_mul_assoc, tmul_smul] using this

end TauCeti.OrderIdeles

/-! ### Left lattices through the opposite algebra -/

namespace TauCeti.OrderIdeles

variable {A : Type*} [CommRing A] [IsDedekindDomain A]
  (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
  {B : Type*} [Ring B] [Algebra A B] (Λ : Subalgebra A B)

/-- The **left lattice of a finite idele of `Λᵒᵖ`**: the lattice `I(α) ⊆ Bᵐᵒᵖ` of a finite idele
`α` of the opposite subalgebra `Λᵒᵖ ⊆ Bᵐᵒᵖ`, read in `B`. A right `Λᵒᵖ`-lattice in `Bᵐᵒᵖ` is a left
`Λ`-lattice in `B`, so this is how ideles describe left `Λ`-lattices. -/
noncomputable def leftLattice (α : FiniteIdeles F Λ.op) : Submodule A B :=
  (lattice F Λ.op α).comap ((MulOpposite.opLinearEquiv A : B ≃ₗ[A] Bᵐᵒᵖ) : B →ₗ[A] Bᵐᵒᵖ)

variable {F Λ}

@[simp]
theorem mem_leftLattice_iff {α : FiniteIdeles F Λ.op} {x : B} :
    x ∈ leftLattice F Λ α ↔ MulOpposite.op x ∈ lattice F Λ.op α :=
  Iff.rfl

/-- **Opposite convention.** The left lattice of `α`, carried to `Bᵐᵒᵖ`, is the right
`Λᵒᵖ`-lattice `I(α)`; in particular its completion at `v` is `α_v Λᵒᵖ_v` by
`TauCeti.OrderIdeles.baseChange_lattice`. -/
theorem map_op_leftLattice (α : FiniteIdeles F Λ.op) :
    (leftLattice F Λ α).map ((MulOpposite.opLinearEquiv A : B ≃ₗ[A] Bᵐᵒᵖ) : B →ₗ[A] Bᵐᵒᵖ) =
      lattice F Λ.op α :=
  Submodule.map_comap_eq_of_surjective (MulOpposite.opLinearEquiv A).surjective _

/-- **The left lattice is a left `Λ`-module.** -/
theorem mul_mem_leftLattice {α : FiniteIdeles F Λ.op} {x y : B} (hy : y ∈ Λ)
    (hx : x ∈ leftLattice F Λ α) : y * x ∈ leftLattice F Λ α :=
  mul_mem_lattice (Λ := Λ.op) hx hy

/-- **The identity idele of `Λᵒᵖ` gives `Λ`** when `A` is not a field. -/
@[simp]
theorem leftLattice_one (hA : ¬IsField A) : leftLattice F Λ 1 = Subalgebra.toSubmodule Λ := by
  ext x
  simp [lattice_one hA]

/-- **The left lattice is a full lattice.** When `Λ` is an `A`-order in `B`, the left lattice of
every finite idele of `Λᵒᵖ` is a full `A`-lattice in `B`. -/
theorem isFullLattice_leftLattice [Algebra F B] [IsScalarTower A F B]
    (hΛ : IntegralOrder.IsOrder F Λ) (α : FiniteIdeles F Λ.op) :
    (leftLattice F Λ α).IsFullLattice F := by
  have := isFullLattice_lattice (IntegralOrder.isOrder_op_iff.2 hΛ) α
  convert Submodule.isFullLattice_map (lattice F Λ.op α)
    (MulOpposite.opLinearEquiv F : B ≃ₗ[F] Bᵐᵒᵖ).symm.toLinearMap
    (MulOpposite.opLinearEquiv F).symm.surjective
  ext x
  simp [Submodule.mem_map, MulOpposite.op_surjective.exists]

variable [Algebra F B] [IsScalarTower A F B]

/-- **Unit change for left lattices.** The left lattices of `α` and `β` agree exactly when
`α⁻¹ β` is a unit idele of `Λᵒᵖ`. -/
theorem leftLattice_eq_leftLattice_iff (hΛ : span F (Λ.op : Set Bᵐᵒᵖ) = ⊤)
    {α β : FiniteIdeles F Λ.op} :
    leftLattice F Λ α = leftLattice F Λ β ↔ α⁻¹ * β ∈ unitIdeles F Λ.op := by
  rw [← lattice_eq_lattice_iff hΛ]
  exact (Submodule.comap_injective_of_surjective (MulOpposite.opLinearEquiv A).surjective).eq_iff

/-- **Principal change for left lattices.** A unit `b` of `Bᵐᵒᵖ` carries the left lattice of `α`
onto that of `bα` by right multiplication with `b` read in `B`. -/
theorem leftLattice_principal_mul (hΛ : span F (Λ.op : Set Bᵐᵒᵖ) = ⊤) (b : (Bᵐᵒᵖ)ˣ)
    (α : FiniteIdeles F Λ.op) :
    leftLattice F Λ (principal F Λ.op hΛ b * α) =
      (leftLattice F Λ α).map (LinearMap.mulRight A (b : Bᵐᵒᵖ).unop) := by
  ext x
  rw [mem_leftLattice_iff, lattice_principal_mul]
  refine (Submodule.mem_pointwise_smul_iff_inv_smul_mem (N := lattice F Λ.op α) (g := b)).trans ?_
  rw [Submodule.mem_map]
  constructor
  · intro hx
    refine ⟨x * (↑b⁻¹ : Bᵐᵒᵖ).unop, hx, ?_⟩
    simp [mul_assoc, ← MulOpposite.unop_mul]
  · rintro ⟨y, hy, rfl⟩
    simpa [Units.smul_def, mul_assoc] using hy

end TauCeti.OrderIdeles

/-! ### Ideles of an order in an algebra over a number field -/

namespace TauCeti.OrderIdeles

open NumberField

variable (K : Type*) [Field K] [NumberField K] {B : Type*} [Ring B] [Algebra K B]
  [Algebra (𝓞 K) B] (Λ : Subalgebra (𝓞 K) B)

/-- The **idele group** `J(Λ)` of a `K`-algebra `B` relative to an `𝓞_K`-subalgebra `Λ`, for a
number field `K`: the product of the units `(K_v ⊗[K] B)ˣ` over the infinite places `v` of `K`
with the finite idele group `J_f(Λ)`. -/
abbrev Ideles : Type _ :=
  (Π v : InfinitePlace K, (v.Completion ⊗[K] B)ˣ) × FiniteIdeles K Λ

namespace Ideles

/-- The subgroup `U(Λ)` of **unit ideles** of `J(Λ)`: all of `(K_v ⊗[K] B)ˣ` at the infinite
places, and the units of `Λ_v` at every finite place. -/
noncomputable def unitIdeles : Subgroup (Ideles K Λ) :=
  (⊤ : Subgroup _).prod (OrderIdeles.unitIdeles K Λ)

variable {K Λ}

@[simp]
theorem mem_unitIdeles {α : Ideles K Λ} :
    α ∈ unitIdeles K Λ ↔ α.2 ∈ OrderIdeles.unitIdeles K Λ := by
  simp [unitIdeles, Subgroup.mem_prod]

variable [IsScalarTower (𝓞 K) K B]

variable (K Λ) in
/-- The **principal ideles** of `J(Λ)`: a unit `b` of `B` has components `1 ⊗ₜ b` at the infinite
places and the finite principal idele `TauCeti.OrderIdeles.principal K Λ hΛ b`. -/
noncomputable def principal (hΛ : span K (Λ : Set B) = ⊤) : Bˣ →* Ideles K Λ :=
  .prod (MonoidHom.pi fun v ↦ Units.map (Algebra.TensorProduct.includeRight :
      B →ₐ[K] v.Completion ⊗[K] B).toMonoidHom) (OrderIdeles.principal K Λ hΛ)

@[simp]
theorem coe_principal_fst_apply (hΛ : span K (Λ : Set B) = ⊤) (b : Bˣ) (v : InfinitePlace K) :
    (((principal K Λ hΛ b).1 v : (v.Completion ⊗[K] B)ˣ) : v.Completion ⊗[K] B) = 1 ⊗ₜ (b : B) :=
  (rfl)

@[simp]
theorem principal_snd (hΛ : span K (Λ : Set B) = ⊤) (b : Bˣ) :
    (principal K Λ hΛ b).2 = OrderIdeles.principal K Λ hΛ b :=
  (rfl)

/-- **Unit change for full ideles.** The lattice `I(α)` of a full idele is that of its finite part,
and `I(α) = I(β)` exactly when `α U(Λ) = β U(Λ)`, that is, when `α⁻¹ β` is a unit idele. -/
theorem lattice_eq_lattice_iff (hΛ : span K (Λ : Set B) = ⊤) {α β : Ideles K Λ} :
    lattice K Λ α.2 = lattice K Λ β.2 ↔ α⁻¹ * β ∈ unitIdeles K Λ := by
  simp [OrderIdeles.lattice_eq_lattice_iff hΛ]

/-- **Principal change for full ideles.** Left multiplication by a unit `b` of `B` carries `I(α)`
onto `I(bα)`. -/
theorem lattice_principal_mul (hΛ : span K (Λ : Set B) = ⊤) (b : Bˣ) (α : Ideles K Λ) :
    lattice K Λ (principal K Λ hΛ b * α).2 = b • lattice K Λ α.2 := by
  simp [OrderIdeles.lattice_principal_mul]

end Ideles

end TauCeti.OrderIdeles
