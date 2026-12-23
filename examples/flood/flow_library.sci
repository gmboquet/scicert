language "1.0";
module hydrology.flow_library version "1";

# A first-order reservoir releases catchment-equivalent depth per second.
# The caller supplies the signed receiver and donor terms in its balances.
component linear_flux(depth: Quantity<"m">, rate: Quantity<"1/s">) -> Quantity<"m/s"> {
    operation = law(value=rate * depth);
    applies = depth >= 0[m] and rate > 0[1/s];
    frame = "catchment_survey";
    support = "catchment";
    missing = "refuse";
    uncertainty = "recession_rate";
    authority = "prediction";
    requires = ["storage_balance"];
}
