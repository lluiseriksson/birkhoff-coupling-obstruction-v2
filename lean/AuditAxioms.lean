/-
  AuditAxioms.lean
  Prints exact axiom dependencies of all headline theorems in BirkhoffCore
  and CoupledSliceObstruction. Must contain ONLY standard Lean axioms
  [propext, Classical.choice, Quot.sound] with ZERO sorryAx / Lean.ofReduceBool / Lean.trustCompiler.
-/
import BirkhoffCore
import CoupledSliceObstruction

open BirkhoffObstruction

-- BirkhoffCore headline theorems
#print axioms crossRatio_twoSided
#print axioms crossRatio_sourceWeighted
#print axioms crossRatio_symWeighted
#print axioms crossRatio_gauge_classify_iff
#print axioms bilinear_crossRatio_bound
#print axioms birkhoff_sos_identity
#print axioms birkhoff_homogeneous_ratio
#print axioms birkhoff_multiplicative_contraction
#print axioms birkhoff_tanh_identity
#print axioms birkhoff_image_sharpness
#print axioms birkhoff_image_sharpness_lower
#print axioms tensor_crossRatio_mul
#print axioms tensor_diameter_exact
#print axioms collatz_wielandt_subinvariant_real
#print axioms collatz_wielandt_real
#print axioms collatz_wielandt_complex
#print axioms ordField_QRat

-- CoupledSliceObstruction headline theorems
#print axioms bondKernel_crossRatio_le
#print axioms bondKernel_crossRatio_antipodal
#print axioms coupled_and_sym_blind_exact
#print axioms birkhoff_contraction_factor_eq
#print axioms volume_degeneration_exp
#print axioms birkhoff_strictly_worse_than_decoupled
#print axioms decoupled_row_sum
#print axioms hyperbolic_convexity_bound
#print axioms decoupled_antipodal_sum_le
#print axioms strong_coupling_odd_rayleigh
#print axioms strong_coupling_row_sum_upper
#print axioms strong_coupling_saturation_sharp
#print axioms bondKernelPow_eq
#print axioms bondPow_pos_and_ratio
#print axioms multistep_blocking_wall
#print axioms decoupled_antipodal_product_const
#print axioms step2_antipodal_expectation_identity
#print axioms openChain_partition_fn
#print axioms step2_open_chain_ferro_worsening
#print axioms step2_L2_exact_formula
#print axioms L2_even_sector_action
#print axioms L2_odd_sector_eigenpairs
#print axioms L2_perron_and_even_eigenpairs
#print axioms L2_complete_eigenvalue_ordering_and_gap
#print axioms L2_basis_completeness_and_simplicity
