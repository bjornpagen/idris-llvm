# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen

BuildIntSettingInfo = provider(fields = ["value"])
BuildStrSettingInfo = provider(fields = ["value"])

def _positive_int_flag_impl(ctx):
    v = ctx.build_setting_value
    if v < 1:
        fail("positive integer required, got %d" % v)
    return BuildIntSettingInfo(value = v)

positive_int_flag = rule(
    implementation = _positive_int_flag_impl,
    build_setting = config.int(flag = True),
)

def _enum_flag_impl(ctx):
    v = ctx.build_setting_value
    if v not in ctx.attr.values:
        fail("invalid flag value %r; expected one of %r" % (v, ctx.attr.values))
    return BuildStrSettingInfo(value = v)

enum_flag = rule(
    implementation = _enum_flag_impl,
    build_setting = config.string(flag = True),
    attrs = {"values": attr.string_list(mandatory = True)},
)
