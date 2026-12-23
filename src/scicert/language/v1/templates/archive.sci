language "1.0";
module templates.archive version "1";

# Read only the exposed fragment. Keep the next record sealed.
# Offsets are zero-based. The first byte could encode the payload length.
input exposed: Array<Integer>;
input fixed_width: Integer;

question record_boundary {
    unknown offset: Integer;
    assume readable = offset >= 0 and offset < len(exposed) and fixed_width > 0;
    constraint octet = exposed[offset] >= 0 and exposed[offset] <= 255;
    alternative fixed_end = offset + fixed_width;
    alternative variable_end = offset + 1 + exposed[offset];
    decision fragment_separates = readable and octet and fixed_end != variable_end
        and max([fixed_end, variable_end]) <= len(exposed);

    # A difference predicts where to look. It cannot identify a field's meaning.
    distinguish boundary between fixed_end, variable_end;
    revision retain_both using boundary = not boundary;
    progress comparable for boundary = fragment_separates;
}
