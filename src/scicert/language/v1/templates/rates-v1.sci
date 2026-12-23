language "1.0";
module science.rates version "1";

# Exact integral only when the rate is affine over the complete interval.
fn affine_volume(left: Quantity<"m^3/s">, right: Quantity<"m^3/s">, span: Quantity<"s">) -> Quantity<"m^3"> {
    return (left+right)*span/2;
}

fn affine_volume_requires(left: Quantity<"m^3/s">, right: Quantity<"m^3/s">, span: Quantity<"s">) -> Bool {
    return span > 0[s] and left >= 0[m^3/s] and right >= 0[m^3/s];
}

# On an affine segment the integral is enclosed by the endpoint
# rectangles and twice its value equals the trapezoid numerator.
fn affine_volume_ensures(left: Quantity<"m^3/s">, right: Quantity<"m^3/s">,
                         span: Quantity<"s">, volume: Quantity<"m^3">) -> Bool {
    return volume >= 0[m^3] and volume*2 == (left+right)*span
        and ((volume >= left*span and volume <= right*span)
          or (volume >= right*span and volume <= left*span));
}
let affine_volume_example = affine_volume_requires(1[m^3/s],3[m^3/s],4[s])
    and affine_volume_ensures(1[m^3/s],3[m^3/s],4[s],affine_volume(1[m^3/s],3[m^3/s],4[s]));
