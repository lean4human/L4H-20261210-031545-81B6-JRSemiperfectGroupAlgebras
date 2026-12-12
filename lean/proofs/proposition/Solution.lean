-- trureturing-ref: be8eb694f6dca314c6079d297ed6aa45725b698a
import Target
import D5.S3.FiniteGroups.GroupAlgebra.DicyclicAtTwo.Conjecture

open D5.S3.FiniteGroups.GroupAlgebra.DicyclicAtTwo

open private dic12_positive_inclusion from
  D5.S3.FiniteGroups.GroupAlgebra.DicyclicAtTwo.Conjecture
open private modularIdempotent modularIdempotent_idempotent no_idempotent_lift_at_two from
  D5.S3.FiniteGroups.GroupAlgebra.DicyclicAtTwo.Obstruction

private def jrTargetModule {R : Type} [Ring R] (M : FGModule R) :
    JRConjecture9.FGModule R where
  carrier := M.carrier
  addCommGroup := M.addCommGroup
  module := M.module
  finite := M.finite

-- Both Grothendieck groups impose the same isomorphism and exact sequence relations.
private theorem jrTransferClass {R : Type} [Ring R] {M N : FGModule R}
    (h : M.cl = N.cl) :
    JRConjecture9.moduleClass (jrTargetModule M) =
      JRConjecture9.moduleClass (jrTargetModule N) := by
  let F := FreeAbelianGroup.map (jrTargetModule (R := R))
  let q := QuotientAddGroup.mk' (JRConjecture9.relations R)
  have hF : FGModule.relations R ≤ (q.comp F).ker := by
    change AddSubgroup.closure {x | FGModule.Relation x} ≤ (q.comp F).ker
    refine (AddSubgroup.closure_le _).mpr ?_
    intro x hx
    change FGModule.Relation x at hx
    change QuotientAddGroup.mk' (JRConjecture9.relations R) (F x) = 0
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    change F x ∈ AddSubgroup.closure {y | JRConjecture9.Relation y}
    apply AddSubgroup.subset_closure
    change JRConjecture9.Relation (F x)
    cases hx with
    | iso X Y e =>
        simpa only [F, map_sub, FreeAbelianGroup.map_of_apply] using
          JRConjecture9.Relation.iso (jrTargetModule X) (jrTargetModule Y) e
    | exact X Y Z f g hf hg he =>
        simpa only [F, map_sub, map_add, FreeAbelianGroup.map_of_apply] using
          JRConjecture9.Relation.exact (jrTargetModule X) (jrTargetModule Y)
            (jrTargetModule Z) f g hf hg he
  let Q := QuotientAddGroup.lift (FGModule.relations R) (q.comp F) hF
  simpa only [Q, q, F, FGModule.cl, JRConjecture9.moduleClass,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.lift_mk, AddMonoidHom.comp_apply,
    FreeAbelianGroup.map_of_apply]
    using congrArg Q h

private theorem jrResidueAtTwo [Fact (Nat.Prime 2)] :
    JRConjecture9.residueAt 2 = localTwoResidue := rfl

private theorem jrPositiveAtTwo [Fact (Nat.Prime 2)] :
    JRConjecture9.PositiveInclusion Dic12 2 := by
  intro P hP
  let projective : FGModule ResidueGroupRing :=
    { carrier := P.carrier
      addCommGroup := P.addCommGroup
      module := P.module
      finite := P.finite }
  obtain ⟨L, _, _, hL⟩ := dic12_positive_inclusion projective hP
  let lattice : JRConjecture9.BasedLattice (JRConjecture9.LocalAt 2) Dic12 :=
    { ι := L.ι
      fintype := L.fintype
      decEq := L.decEq
      action := L.action }
  refine ⟨lattice, ?_⟩
  rw [jrResidueAtTwo]
  have hClass := jrTransferClass hL
  change JRConjecture9.moduleClass (lattice.extendedModule localTwoResidue) =
    JRConjecture9.moduleClass P at hClass
  exact hClass

private theorem jrNoLiftAtTwo [Fact (Nat.Prime 2)] :
    ¬ JRConjecture9.LiftsResidueIdempotents Dic12 2 := by
  intro h
  obtain ⟨lift, hLift, hCoeff⟩ := h modularIdempotent modularIdempotent_idempotent.eq
  apply no_idempotent_lift_at_two
  refine ⟨lift, hLift, ?_⟩
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  have hg := hCoeff g
  rw [jrResidueAtTwo] at hg
  first
  | exact hg
  | erw [MonoidAlgebra.coeff_mapRingHom]
    exact hg

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact jrNoLiftAtTwo ((h Dic12 2).mpr jrPositiveAtTwo)
