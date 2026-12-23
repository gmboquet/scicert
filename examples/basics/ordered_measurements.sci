language "1.0";
module quantum.projective version "1";

claim probability {
  initial = bloch(["0/1", "0/1", "1/1"]);
  operations = [discard(["0/1", "0/1", "1/1"]), discard(["1/1", "0/1", "0/1"])];
  observable = ["0/1", "0/1", "1/1"];
  outcome = "plus";
  scope = "unconditional";
  equals = "1/2";
}
