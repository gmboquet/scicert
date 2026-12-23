# Scientific methods by question

[All examples](../examples/README.md) · [First study](first-study.md) · [Language reference](language-reference.md) · [Glossary](glossary.md)

**Would a revised catchment model give people an hour of useful warning?**
Start with the decision, the information available at issue time and an
observation that could distinguish the proposed explanations. A change
in the gauge can look like a change in runoff.

The linked SciCert programs use constructed scenarios, synthetic readings
or declarations of inputs still needed. The calculations below are
analytical expectations under the stated assumptions. Links to checker
source describe the mathematical contract. They carry no field verdict.

| Method | Question | Start with |
| --- | --- | --- |
| PDEs and statistics | Is a finite-element approximation accurate enough for a downstream validation decision? | [Diffusion and coupled reservoirs](diffusion-validation.md) |
| Forward balance | Where does the water go? | [Flood paths](#runoff-and-warning-time) |
| Measurement projection | Does the gauge observe the quantity in the decision? | [Instrument support](#a-gauge-that-changes-the-answer) |
| Error accounting | Can refinement settle the question? | [Storage bounds](#how-much-accuracy-is-enough) |
| Inference and model comparison | Which mechanisms can the data rule out? | [Drawdown and stress](#two-inverse-problems) |
| Geometry and chronology | Can two observations describe the same history? | [Geological controls](#geological-controls) |
| Transport and mechanics | Does the approximation preserve the required balance? | [Continuum models](#transport-waves-and-mechanics) |
| Independent reference calculation | Does the procedure reproduce a result known by another method? | [Cross-science comparisons](#cross-science-comparisons) |

## Runoff and warning time

The [forecast](../examples/flood/forecast.sci) imports a
[linear release law](../examples/flood/flow_library.sci).
Add the equations for soil, fast flow, groundwater and channel storage.
Internal transfers cancel. The combined depth changes by rain minus
evaporation and routed loss. Check this identity before adjusting the
infiltration law. Discharge at the outlet also depends on area and the
delivered fraction.

Keep each rain path paired with its evaporative demand and weight. The
decision compares the probability of crossing 2.5 m³/s in hourly mean
discharge with 0.35. If only the wetter path crosses, its assigned weight
of 0.4 would trigger the rule. A first crossing one hour after issue
leaves only 3,480 seconds after the 120-second delivery delay. The
warning would miss the required lead even though it anticipated the event.

* **Change the process.** The [paired study](../examples/flood/revisions.sci)
  and its [library](../examples/flood/flow_library.sci)
  allow a comparison between infiltration proportional to the unsaturated
  fraction and infiltration proportional to its square. For a fraction
  strictly between zero and one, squaring reduces uptake at fixed supply.
  Compare soil storage and outlet timing under the same weather.
* **Change the instrument.** Hold the flow law fixed and change only
  the response curve. Independent calibration across the relevant flow
  range could separate a rating error from a hydrological error.
* **Change delivery.** The [dispatch design](../examples/flood/delivery.sci)
  separates shared queue and calculation times from alternative radio
  and siren delays. A faster forecast cannot compensate for every late
  delivery. Record missed alerts and quiet periods as well as hits.

For a smaller design, the [warning question](../examples/flood/warning.sci)
defines the policy and observations needed to test a forecast. The
[two outlets](../examples/drainage/outlets.sci) use one
[gate law](../examples/drainage/gates.sci) with different
limits and averaging windows. Use these declarations to inspect the
requirements before supplying any field inputs.

## A gauge that changes the answer

Compare [an endpoint](../examples/drainage/instant.sci)
with [an hourly mean](../examples/drainage/average.sci).
Both use the [drainage library](../examples/drainage/drainage_library.sci).
They refer to different outlets and limits. To isolate the measurement
effect, use one hypothetical flow history for the second instrument.

| Interval length | Mean flow in m³/s | Weight | Quadratic response in m³/s |
| ---: | ---: | ---: | ---: |
| 900 s | 0.2 | 1/4 | 0.04 |
| 1,800 s | 0.6 | 1/2 | 0.36 |
| 900 s | 1.0 | 1/4 | 1.00 |

The physical mean is **0.60 m³/s**, exactly the marsh limit. The
[measurement operator](../src/scicert/language/v1/measurement_operator.py)
applies the signed response `q × |q| / scale` to each modeled interval,
with scale 1 m³/s here. The weighted response is **0.44 m³/s**. Applying
the response once to the mean gives **0.36 m³/s**. That 0.08 m³/s gap
appears even with perfect arithmetic. Compare the observed response
with 0.44 and apply the physical limit to 0.60. At equality, even small
unresolved physical errors can change the decision.

The held intervals arrive 120 seconds after the hour ends. A missing
interval leaves this comparison open. Renormalizing the other two weights
would silently change the target.

## How much accuracy is enough?

The [affine reservoir](../examples/storage/mean_volume.sci) starts
at 1 m³ and drains at `0.01 V` per second. The exact ten-second mean is
`(1 − exp(−0.1)) / 0.1` m³, about 0.951626 m³. Compare like quantities.
The final volume, about 0.904837 m³, answers a different question.

The proposed band is 0.952 ± 0.020 m³. Both the distance of the computed
center from 0.952 and the error radius consume the allowance. Before
including discretization, the six proposed effects give two possibilities.

* [Separate disturbances](../examples/storage/separate_errors.sci)
  give a worst-case sum of 0.050 m³. Improving the time step alone
  cannot meet a 0.020 m³ allowance.
* [Shared disturbances](../examples/storage/shared_errors.sci)
  give `|0.008 − 0.007| + |0.014 − 0.013| + 0.002 + 0.006 = 0.010` m³.
  The cancellation requires evidence that each pair responds with the
  stated signs to the same disturbance. Shift the common time mark in a
  calibration experiment and measure both responses.

The [error calculation](../src/scicert/language/v1/error_budgets.py)
separates the numerical comparison from the full physical budget.
For a [conflicting reference](../examples/storage/conflicting_reference.sci),
recover its clock, averaging window and drain coefficient. For
[unbounded leakage](../examples/storage/unknown_leakage.sci),
measure initial and final volumes and total outflow independently.

Compare the [scalar](../examples/storage/scalar.sci) and
[coupled](../examples/storage/coupled.sci) declarations
when selecting an integrator. Preserve internal exchange in the combined
balance. An [insufficient refinement budget](../examples/storage/insufficient_steps.sci)
calls for a cost and accuracy decision. A [quadratic loss](../examples/storage/nonlinear.sci)
requires a method whose premises cover the nonlinear law. Extra steps
alone cannot make a linear theorem applicable.

## Two inverse problems

**Water supply.** In the [tank study](../examples/storage/drawdown.sci),
the initial inventory is 1 m³. With withdrawal `r` in m³/s and no return,
the ten-second volume is `1 − 10r`. At 0.020 m³/s this gives 0.80 m³,
above the 0.75 m³ reserve. Two constructed gauges read 0.80 m³ with
opposite responses to a common datum shift. Retain one shift for both.
If half the flow returns, the same rate range of 0.015 to 0.025 m³/s
gives 0.875 to 0.925 m³. Even the smallest value exceeds either reading
by more than the combined 0.015 m³ noise and datum allowance. This
distinction depends on the assumed rate range and calibration. Preserve
the separate confirmation reading for later assessment.

**Geothermal delivery.** In the [well pair](../examples/geothermal/stress.sci),
effective stress is `5 − 0.5 × 2 = 4` MPa, equal to the reference stress.
Every sensitivity gives the same exponential factor of one. A more
precise temperature at this operating point cannot distinguish the
constant and stress-dependent permeability laws. Vary effective stress
and measure pressure drop and flow together at controlled viscosity.

The [geothermal delivery design](../examples/geothermal/design.sci)
combines pressure, cooling, displacement and delivered heat. A thermal
target alone cannot decide whether the proposed operation is viable.

At [the constructed equilibrium](../examples/geothermal/forecast.sci),
1 kg/s at 350 K with heat capacity 4,200 J/(kg K) yields 210 kW above
the 300 K datum, or 756 MJ in an hour. Compare this gross quantity with
the heat deliverable before any possible pressure, motion or temperature
violation. The [paired revision](../examples/geothermal/revision.sci)
keeps those operating requirements visible.

## Geological controls

| Topic and decision | What to preserve | A useful challenge |
| --- | --- | --- |
| [Structural geology](../src/scicert/evidence/structural_orientation.py) · Can two attitudes be compared? | Whole-degree bearings, dip and side. For an inclined plane dipping toward 135°, right-hand strike is 045°. | Horizontal planes have no unique strike. For a vertical plane compare strike modulo 180°. |
| [Plate reconstructions](../src/scicert/evidence/paleogeography.py) · Could two depositional sites share a proposed relation? | Use the same deposition time within a rotation stage for both sites, conditional on the frame and chronology. | Choosing favorable ages separately may invent agreement. Test the projected separation over the joint interval. |
| [Age–depth control](../src/scicert/evidence/chronology_observations.py) · Is a dated horizon compatible? | Convert axis direction and units before interpolation. Infer the common shift from calibration controls alone. | Two controls may each fit different shifts while their joint interval is empty. Keep the withheld dates separate. |
| [Fossil counts](../src/scicert/evidence/fossil_observations.py) · Does a missing class challenge a history? | Track sampling, detection limits, censoring and misclassification, including the unknown class. | A low detection probability can explain a zero. Independent recovery estimates could rule that explanation out. |
| [Basin thermal history](../src/scicert/evidence/basin_thermal_history.py) · Which burial histories remain possible? | Each dated stage determines residence time and a temperature under the selected geothermal gradient. Compare predicted conversion through the maturity measurement model. | A shorter hot stage and a longer cool stage can give the same conversion. A second dated temperature constraint may discriminate. |

## Transport, waves and mechanics

**Groundwater.** For steady one-dimensional flow through layers in series,
the [Darcy calculation](../src/scicert/evidence/darcy_travel.py) uses
`q = head fall / Σ(length / conductivity)`. Consider two layers 10 and
20 m long, conductivities 0.0002 and 0.0001 m/s, effective porosities
0.25 and 0.20, and total head fall 2.5 m. The shared flux is 0.00001 m/s.
Using pore speed `q / porosity` gives travel times of 250,000 and
400,000 s. Equal heads give stagnant flow and no finite advective travel
time. A tracer arrival also depends on dispersion and reaction.

For a pumping response, the [confined radial Theis model](../src/scicert/evidence/theis.py)
uses `u = r² S / (4 T t)` with radius, storativity, transmissivity and
elapsed time. Its well-function enclosure requires `2⁻⁴⁰ ≤ u ≤ 16`.
Check that range before interpreting a discrepancy. Compare at several
radii and elapsed times before attributing it to transmissivity.

**Moving channels.** The [reach study](../examples/calibration/moving.sci)
uses velocity relative to each moving face. At a fluid speed of 1 m/s
and inlet speed 0.25 m/s, 0.75 kg enters in the first second for
1 m² area and 1 kg/m³ inlet concentration. The [mass ledger](../examples/calibration/moving.md)
explains why a moving volume mean differs from a point sample. A
[reaction and transport split](../src/scicert/numerics/reactive_split.py)
introduces a separate approximation to investigate.

**Coastal hydraulics.** Compare cell averages against the
[lake-at-rest reference](../src/scicert/numerics/lake_rest_reference.py)
to isolate spurious motion over topography. Use the
[Ritter reference](../src/scicert/numerics/dry_bed_reference.py) for a
frictionless front. The [linear variable-depth wave model](../src/scicert/numerics/variable_tsunami_certificates.py)
assumes a fully wet domain and static bathymetry. Inundation and
earthquake forcing need separate models and evidence.

**Rock mechanics.** The [coupled continuum calculation](../src/scicert/numerics/thermoelastic_coupled_continuum_certificates.py)
uses equilibrated heat flux and stress to bound total energy error.
A local displacement limit also needs a justified relation between
that error and the quantity at the instrument. Preserve boundary
conditions, mesh geometry and sensor support when refining.

## Cross-science comparisons

| Constructed reference | Independent reasoning | What could still be wrong? |
| --- | --- | --- |
| [Routing](../examples/balances/routing.sci) and [arrival](../examples/balances/arrival.csv) | The [analytic solution](../examples/balances/README.md) gives a first crossing near 3.845 minutes. Compare in seconds with the numerical bracket. | A storage error bound alone cannot control crossing time near a flat trajectory. |
| [Surface and aquifer](../examples/balances/exchange.sci) and [station](../examples/balances/station.csv) | Surface plus aquifer minus cumulative inflow stays at 10 m³. | The total can be correct while the time of recharge is wrong. Compare each scheduled measurement. |
| [Reversible chemistry](../examples/balances/reversible.sci) and [assay](../examples/balances/assay.csv) | One mole is conserved. Forward and reverse rates in ratio 2 to 1 imply an equilibrium product amount of 2/3 mol. | Equilibrium alone does not determine the turnover rate. Use transient measurements. |
| [Thermal exchange](../examples/calibration/thermal.sci) | Two equal heat capacities and total energy 700 J give a constant mean of 350 K. | A wrong contact law can preserve energy. Fit on one probe and compare the second. |
| [Quadratic transfer](../examples/calibration/transfer.sci) and [renamed transfer](../examples/calibration/renamed_transfer.sci) | One million cm³ equals 1 m³. Match the physical roles, signs and invariant after renaming. | A changed exponent or missing transfer term changes the mathematics. Reconstruct the evidence for each source. |
| [Complex amplitude](../examples/basics/exact_complex.sci) | The conjugate of `3 + 4i` m has squared magnitude 25 m². | Magnitude alone loses phase information. |
| [Sample moments](../examples/basics/moments.sci) | For 1, 2, 3, 4 the mean is 5/2 and sample variance is 5/3. | A correct denominator cannot establish independence. |
| [Ordered measurements](../examples/basics/ordered_measurements.sci) | Starting at positive z, discarding z and then x outcomes gives unconditional probability 1/2 for the final positive z result in the stated projective model. | Conditioning on a recorded outcome changes the question. |

The linked programs, constructed readings and mathematical interfaces
are credited to [SciCert contributors](../LICENSE). The Darcy, Theis
and Ritter comparisons use the specific idealizations in the linked
implementations. For any new application record the original source,
observations, calibration and authority for their use. Keep a changed
hypothesis and its evidence separate from the original [when migrating](migration.md).
