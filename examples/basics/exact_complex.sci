language "1.0";
module examples.exact_complex version "1";

record Summary {
    phasor: Complex<Quantity<"m">>;
    magnitude_squared: Quantity<"m^2">;
    positive_scale_keeps_phase: Bool;
}

let phasor = complex(3[m], 4[m]);
let reflected = conjugate(phasor);
let result = Summary(
    phasor = reflected,
    magnitude_squared = norm_squared(phasor),
    positive_scale_keeps_phase = same_phase(phasor, 2 * phasor)
);
