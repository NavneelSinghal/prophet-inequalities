"""Non-optional verification checks, with a claim name and diagnostic context.

An exception means that the proposed certificate was not established. It does
not, by itself, prove the mathematical inequality false.
"""


class VerificationError(AssertionError):
    """A certificate condition failed (never disabled by Python -O)."""


def check(condition, claim, *context):
    """Require the named condition; include exact diagnostics on failure."""
    if not condition:
        suffix = ': ' + ', '.join(map(str, context)) if context else ''
        raise VerificationError(claim + suffix)
