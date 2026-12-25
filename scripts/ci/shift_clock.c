/* Moves the wall clock of the program it is preloaded into (Linux, glibc) by
 * SHIFT_CLOCK_DAYS days, and of every program that one starts. The nightly's
 * tests-ahead job runs the suites with it (scripts/ci/ahead.sh), so a test with a
 * date in it that expires fails there first (#5025). The monotonic clock, which
 * timeouts read, and files' times are left alone.
 */
#define _GNU_SOURCE
#include <stdlib.h>
#include <sys/syscall.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

static time_t shift(void)
{
    const char *days = getenv("SHIFT_CLOCK_DAYS");
    return days ? (time_t)atol(days) * 86400 : 0;
}

int clock_gettime(clockid_t clock, struct timespec *now)
{
    int failed = (int)syscall(SYS_clock_gettime, clock, now);
    if (!failed && (clock == CLOCK_REALTIME || clock == CLOCK_REALTIME_COARSE))
        now->tv_sec += shift();
    return failed;
}

int gettimeofday(struct timeval *restrict now, void *restrict zone)
{
    struct timespec real;
    (void)zone;
    if (clock_gettime(CLOCK_REALTIME, &real))
        return -1;
    now->tv_sec = real.tv_sec;
    now->tv_usec = real.tv_nsec / 1000;
    return 0;
}

time_t time(time_t *out)
{
    struct timespec real;
    if (clock_gettime(CLOCK_REALTIME, &real))
        return (time_t)-1;
    if (out)
        *out = real.tv_sec;
    return real.tv_sec;
}
