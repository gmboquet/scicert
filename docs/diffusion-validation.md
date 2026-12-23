# From diffusion to a decision about prediction error

[Run the example](../examples/diffusion/README.md) · [All examples](../examples/README.md)

**Can we support a mean absolute error of at most 0.20 for the downstream
state at time 1?** A two-dimensional diffusion model drives two connected
reservoirs. We need a bound on the error in the predicted state before we
can separate numerical error from uncertainty in a sample of readings.

All quantities are nondimensional. The [worked example](../examples/diffusion/validation.py)
uses constructed readings. The [Lean file](../src/scicert/proofs/Examples/DiffusionValidation.lean)
contains a proof for the coarse mesh and a conditional statistical theorem.
The [regression tests](../tests/test_diffusion_validation.py) also try an
unbalanced flux, an unjustified error bound and a sample with too few rows.

From the [repository root after installation](../README.md#install-and-run), run

```sh
python examples/diffusion/validation.py
python -m pytest -q tests/test_diffusion_validation.py
```

## 1. Solve a mixed boundary value problem

On the unit square, solve $-\Delta u = 1$ with $u = 0$ on the left and
bottom edges and zero outward normal derivative on the right and top.
Split the square along $x+y=1$. Let $L$ denote the lower triangle and $U$
the upper one. The downstream model uses this scalar output

$$
q = \int_L \partial_x u \, dA + \tfrac12 \int_U \partial_y u \, dA.
$$

The continuous piecewise linear (P1) approximation has one free node at
$(1,1)$. Its basis function is $\max(0,x+y-1)$. The integral of its squared
gradient is 1. Its load integral is $1/6$, so the nodal solution is $1/6$.
On the upper triangle the gradient is $(1/6,1/6)$, giving $q_h=1/24$.

An exact solve of that discrete equation still leaves spatial error.
Use the flux $z=((1-x)/2,(1-y)/2)$. Its divergence is $-1$, the interior
normal components cancel, and its outward flux vanishes on the two
Neumann edges. These identities let the [flux checker](../src/scicert/numerics/equilibrated_flux_certificates.py)
bound the energy error by the norm of $z-\nabla u_h$.
The output weight has squared norm $5/8$, so $4/5$ bounds its norm.
Multiplying by the energy bound gives the output radius.

| Triangles | Squared flux residual | Energy bound | Output interval |
| ---: | ---: | ---: | --- |
| 2 | 5/36 | 3/8 | 1/24 ± 3/10 |
| 8 | 1/16 | 1/4 | 1/8 ± 1/5 |

The exact solution is the same on both meshes. The reduction in the
residual is evidence about these two meshes. It gives no general rate of
convergence.

## 2. Propagate the forcing into the reservoirs

The reservoirs start empty and follow $x'=q-x$ and $y'=x-y$. For a
constant input, $y(1)=(1-2/e)q$. The fine mesh output radius of 0.20
alone gives a downstream radius of about 0.0528, above the 0.01
numerical allowance. The test rejects that interval.

For this geometry and loading there is an independent
[spectral calculation](../src/scicert/numerics/mixed_square_reference.py).
It uses eight half-integer sine modes per axis and a bound on the omitted
modes. The example intersects the two finite-element enclosures and the
spectral enclosure for the **same** output. Disjoint intervals would stop
the calculation. A different geometry or boundary condition would require
a new reference.

The [Taylor calculation](../src/scicert/numerics/dynamics_certificates.py)
propagates each endpoint through the coupled equations and accounts for
the polynomial residual. Linearity in the constant input makes the hull
of the endpoint bounds sufficient. The downstream range is about
**0.034634 to 0.050253**. The midpoint has a worst-case error below 0.01.
All decisions use the unrounded rational bounds.

## 3. Test a statistical claim

Fix one model before looking at confirmation data. Let $X_i$ be the
absolute error of the exact downstream prediction against reading $i$,
and $Y_i$ the same loss computed at the midpoint. Assume the readings
and the true prediction are in $[0,1]$. The loss is bounded by 1.
The reverse triangle inequality gives $|X_i-Y_i|\leq 0.01$ uniformly.

For 128 independent measurable losses with a common mean, a two-sided
Hoeffding bound with sampling radius $1/8$ has tail at most
$2\exp(-2\cdot128/64)=2e^{-4}<0.05$. The
[bounded-mean checker](../src/scicert/evidence/bounded_iid.py) verifies
the inequality using a rational lower bound on the exponential. Add the
numerical allowance once to obtain a total radius of **0.135**. The
numerical error may be common to all observations. Averaging it away
would understate the uncertainty.

The three controls each use 64 pairs of readings (0.05, 0.10) with the
indicated shift. They exercise the decision rule. They cannot establish
the independence, provenance or sampling law of actual observations.

| Shift | Conditional mean loss interval, rounded | Decision at 0.20 |
| ---: | --- | --- |
| 0 | [0, 0.167557] | Supported |
| 0.15 | [0.047557, 0.317557] | Inconclusive |
| 0.40 | [0.297557, 0.567557] | Refuted |

### A failure caused by dependence

Now consider readings that equal 0 or 1 with equal probability.
The true mean absolute error is exactly 1/2 for every prediction in
$[0,1]$. Enumerating all 129 possible counts of ones with their binomial
probabilities gives a **0.0996%** chance of missing that mean with
independent readings. Copy a single draw into all 128 rows and the same
interval misses the mean **100%** of the time. The row count stayed fixed.
The independence assumption failed.

For a field study, identify the independent experimental units, reserve
confirmation measurements, document sensor bias and establish the stated
support. If readings share a storm or instrument, justify a model of that
dependence or analyze independent blocks with a bound appropriate to their
number. Leave population performance unresolved without such evidence.

## What the proofs cover

| Source | Scope |
| --- | --- |
| [Mixed Poisson problem](../src/scicert/proofs/SciCert/FEM/MixedSquareProblem.lean) and [P1 trial](../src/scicert/proofs/SciCert/FEM/MixedSquareP1.lean) | Existence of the weak solution and the energy enclosure for a checked trial and flux. |
| [Worked proof](../src/scicert/proofs/Examples/DiffusionValidation.lean) | The two-triangle packet has squared residual 5/36. The continuous output lies in [−31/120, 41/120]. The proof also specializes conditional coverage to the sample size, error allowances and risk above. |
| [Transfer theorem](../src/scicert/proofs/SciCert/Dynamics/FEMForcingTransfer.lean) | The coupling conclusion requires stagewise forcing and trajectory enclosures. Supplying these premises for a particular integrator is a separate obligation. |
| [Bounded observations](../src/scicert/proofs/SciCert/Statistics/BoundedIID.lean) | The probability bound assumes independence, common expectation, measurability, bounded support and uniform numerical accuracy. |

The refined mesh, spectral reference and Taylor run are Python checks.
The Lean statements do not certify those program executions or the
origin of observations. See [proof dependencies](building.md#check-formal-claims)
for the Lean environment.

For a two-way interaction, compare the [thermoelastic error theorem](../src/scicert/proofs/SciCert/Coupling/TwoWayThermoelastic.lean)
with the [continuum checker](../src/scicert/numerics/thermoelastic_coupled_continuum_certificates.py).
It bounds temperature, interface and displacement errors using all three
residuals and a bound on feedback strength.
