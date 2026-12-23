language "1.0";
module examples.moments version "1.0";

record Summary {
    count: Integer;
    mean: Rational;
    sample_variance: Rational;
}

fn summarize(values: Array<Rational>) -> Summary {
    let count = len(values);
    let center = mean(values);
    var squared_deviations: Rational = 0;
    for value in values {
        let difference = value - center;
        squared_deviations := squared_deviations + difference * difference;
    }
    return Summary(count, center, squared_deviations / (count - 1));
}

let result = summarize([1, 2, 3, 4]);
