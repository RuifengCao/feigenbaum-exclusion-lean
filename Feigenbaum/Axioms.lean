import Feigenbaum
import Feigenbaum.FareyInstances
import Feigenbaum.BoundedErrorTriangularPolynomial
import Feigenbaum.Certificates.DeltaPpublishedD5
import Feigenbaum.Certificates.AlphaPositivePpublishedD5
import Feigenbaum.DualCertificates.EPlusPiP500D40
import Feigenbaum.DualCertificates.ETimesPiP500D40
import Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked

-- Kernel axiom audit for all headline checker, Tier A, Tier C, and calibration theorems.
-- Every printed dependency must be a subset of [propext, Classical.choice, Quot.sound].

-- Checker soundness
#print axioms Feigenbaum.FareyCertificate.excludes
#print axioms Feigenbaum.MatrixData.excludes
#print axioms Feigenbaum.TriangularDualData.polynomial_excludes
#print axioms Feigenbaum.BoundedErrorTriangularData.polynomial_excludes

-- Tier A (fully internal unconditional enclosures: e + pi, e * pi)
#print axioms Feigenbaum.e_plus_pi_interval_excludes
#print axioms Feigenbaum.e_times_pi_interval_excludes
#print axioms Feigenbaum.e_plus_pi_polynomial_degree5_exclusion
#print axioms Feigenbaum.e_times_pi_polynomial_degree5_exclusion
#print axioms Feigenbaum.e_plus_pi_polynomial_degree10_exclusion
#print axioms Feigenbaum.e_times_pi_polynomial_degree10_exclusion
#print axioms Feigenbaum.e_plus_pi_polynomial_degree20_exclusion
#print axioms Feigenbaum.e_times_pi_polynomial_degree20_exclusion
#print axioms Feigenbaum.e_plus_pi_polynomial_degree40_exclusion
#print axioms Feigenbaum.e_times_pi_polynomial_degree40_exclusion

-- Tier C (conditional on published 500-digit enclosures: delta, alpha > 0)
#print axioms Feigenbaum.delta_interval_excludes
#print axioms Feigenbaum.alpha_positive_interval_excludes
#print axioms Feigenbaum.Certificates.DeltaPpublishedD5.excludes
#print axioms Feigenbaum.Certificates.AlphaPositivePpublishedD5.excludes
#print axioms Feigenbaum.TriangularDualCertificates.DeltaPpublishedD5.excludes
#print axioms Feigenbaum.Certificates.DeltaPpublishedD10.excludes
#print axioms Feigenbaum.Certificates.AlphaPositivePpublishedD10.excludes
#print axioms Feigenbaum.Certificates.DeltaPpublishedD20.excludes
#print axioms Feigenbaum.Certificates.AlphaPositivePpublishedD20.excludes
#print axioms Feigenbaum.DualCertificates.DeltaPpublishedD50FiniteBlocks.excludes_cached
#print axioms Feigenbaum.DualCertificates.AlphaPositivePpublishedD50FiniteBlocks.excludes_cached
#print axioms Feigenbaum.TriangularDualCertificates.DeltaPpublishedD50FiniteCached.excludes
#print axioms Feigenbaum.TriangularDualCertificates.AlphaPositivePpublishedD50FiniteCached.excludes
#print axioms Feigenbaum.TriangularDualCertificates.DeltaPpublishedD20ListBlocked.excludes
