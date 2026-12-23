language "1.0";
module templates.water_balance version "1";

# Constant inflow and outflow over one interval in a single tank.
# Use this balance while the tank has water and does not overflow.
input initial_storage: Quantity<"m^3">;
input inflow: Quantity<"m^3/s">;
input outflow: Quantity<"m^3/s">;
input duration: Quantity<"s">;

let result: Quantity<"m^3"> = initial_storage + (inflow - outflow) * duration;
