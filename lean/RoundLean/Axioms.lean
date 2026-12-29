/-
The main results as Lean prints them, and the axioms that they use.  The expected output is in results/axioms.txt: every theorem uses
only `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms of Lean and Mathlib.
-/
import RoundLean.Main
import RoundLean.Complements
import RoundLean.Explicit.Bounds
import RoundLean.Explicit.Partition68
import RoundLean.Explicit.Partition92
import RoundLean.Explicit.Partition1169

-- Theorem 1
#print RoundLean.MainStatement
#check @RoundLean.main
#print axioms RoundLean.main
-- the lower bound, for any finite index type; the upper bound, piece by piece
#check @RoundLean.lower_bound
#print axioms RoundLean.lower_bound
#print axioms RoundLean.upper_bound
-- complements: every square; the radii; the constant
#check @RoundLean.main_every_square
#print axioms RoundLean.main_every_square
#check @RoundLean.every_square_iff
#print axioms RoundLean.every_square_iff
#check @RoundLean.radii
#print axioms RoundLean.radii
#check @RoundLean.gammaStar_digits
#print axioms RoundLean.gammaStar_digits
#check @RoundLean.gammaStar_unique
#print axioms RoundLean.gammaStar_unique
#check @RoundLean.damian_orourke_radius
#print axioms RoundLean.damian_orourke_radius
-- Theorem 2
#check @RoundLean.exists_partition_68
#print axioms RoundLean.exists_partition_68
#check @RoundLean.exists_partition_92
#print axioms RoundLean.exists_partition_92
#check @RoundLean.exists_partition_1169
#print axioms RoundLean.exists_partition_1169
#check @RoundLean.bestRatio_mem
#print axioms RoundLean.bestRatio_mem
